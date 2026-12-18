--------------------------- MODULE EleccionDeRama ---------------------------
(***************************************************************************)
(* Un nodo de ethlambda (red Lean) que recibe bloques y votos, elige la    *)
(* cabeza, guarda los puntos justificado y finalizado, y borra datos       *)
(* viejos cuando la finalizacion avanza.                                   *)
(*                                                                         *)
(* Codigo modelado: lambdaclass/ethlambda, commit a1a6bd30                 *)
(*   crates/blockchain/src/store.rs        on_block_core, update_head,     *)
(*                                         validate_attestation_data       *)
(*   crates/blockchain/fork_choice         compute_lmd_ghost_head          *)
(*   crates/blockchain/state_transition    is_valid_vote, try_finalize     *)
(*   crates/storage/src/store.rs           update_checkpoints,             *)
(*                                         prune_live_chain,               *)
(*                                         prune_finalized_states          *)
(*                                                                         *)
(* La lista de simplificaciones esta en el README de esta carpeta.         *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences, TLC

CONSTANTS
    Validadores,  \* conjunto de validadores
    MaxTurno,     \* ultimo turno (slot) que se explora
    VotosJuntos,  \* TRUE: en cada turno votan todos igual, o nadie
    Intervalo,    \* cada cuantos turnos hay un estado completo (real: 1024)
    Desempate,    \* "mayor" o "menor": que bloque gana con igual peso
    Poda,         \* "actual" (como el codigo) o "prudente" (alternativa)
    Memoria,      \* TRUE: el nodo todavia lee estados que ya borro del disco
    Falla         \* "ninguna", o un error puesto a proposito

VARIABLES
    turno,        \* reloj de la red
    etapa,        \* "red": se arma la historia; "nodo": el nodo la recibe
    arbol,        \* todos los bloques creados; el 0 es el genesis
    votos,        \* todos los votos emitidos
    importados,   \* bloques que el nodo ya proceso
    visto,        \* ultimo voto conocido de cada validador
    cabeza, jus, fin,
    vivos,        \* bloques visibles para elegir cabeza (tabla LiveChain)
    corte         \* los estados de turnos menores ya se borraron

red  == <<turno, etapa, arbol, votos>>
nodo == <<importados, visto, cabeza, jus, fin, vivos, corte>>
vars == <<red, nodo>>

-----------------------------------------------------------------------------
Bloques     == DOMAIN arbol
T(b)        == arbol[b].turno
\* a esta en la rama de b (o es b)
EnRama(a, b) == a \in arbol[b].rama
Quorum(S)   == 3 * Cardinality(S) >= 2 * Cardinality(Validadores)
Maximo(S)   == CHOOSE x \in S : \A y \in S : y <= x
Minimo(S)   == CHOOSE x \in S : \A y \in S : y >= x
SinVoto     == [turno |-> 0, cabeza |-> 0]

\* slot_is_justifiable_after: distancia <= 5, cuadrado, o n*(n+1)
Justificable(t, f) ==
    /\ t > f
    /\ \/ t - f <= 5
       \/ \E n \in 1..(t - f) :
            \/ n * n = t - f
            \/ Falla # "sinOblongos" /\ n * (n + 1) = t - f

-----------------------------------------------------------------------------
(* Funcion de transicion: que justifica y finaliza un bloque.              *)
(* Un "enlace" es un par fuente -> destino con votos de 2/3.               *)

EnlacesConQuorum(p, t) ==
    LET utiles == {v \in votos : v.turno < t /\ v.cabeza \in arbol[p].rama}
        pares  == {<<v.fuente, v.destino>> : v \in utiles}
    IN {e \in pares :
            Quorum({v.quien : v \in {u \in utiles :
                        u.fuente = e[1] /\ u.destino = e[2]}})}

EsJustificado(s, b) == T(b) <= T(s.f) \/ b \in s.js

AplicarEnlace(s, e) ==
    LET src == e[1]
        dst == e[2]
        valido == /\ EsJustificado(s, src)
                  /\ ~EsJustificado(s, dst)
                  /\ T(dst) > T(src)
                  /\ Justificable(T(dst), T(s.f))
        finaliza == /\ T(src) > T(s.f)
                    /\ \A t \in (T(src) + 1)..(T(dst) - 1) :
                            ~Justificable(t, T(s.f))
    IN IF ~valido THEN s
       ELSE [j  |-> IF T(dst) > T(s.j) THEN dst ELSE s.j,
             f  |-> IF finaliza THEN src ELSE s.f,
             js |-> s.js \cup {dst}]

\* Cuerpos posibles: ningun enlace, uno, o dos en algun orden.
Cuerpos(p, t) ==
    LET E == EnlacesConQuorum(p, t)
    IN {<<>>} \cup {<<e>> : e \in E}
              \cup {<<e, g>> : e \in E, g \in E}

Post(p, cuerpo) ==
    LET s0 == [j |-> arbol[p].j, f |-> arbol[p].f, js |-> arbol[p].js]
        s1 == IF Len(cuerpo) >= 1 THEN AplicarEnlace(s0, cuerpo[1]) ELSE s0
    IN IF Len(cuerpo) >= 2 THEN AplicarEnlace(s1, cuerpo[2]) ELSE s1

-----------------------------------------------------------------------------
(* La red: pasa el tiempo, alguien propone, los validadores votan.         *)
(*                                                                         *)
(* Nada de lo que hace la red depende del nodo. Por eso se arma primero    *)
(* toda la historia y despues el nodo la recibe en cualquier orden: da los *)
(* mismos estados del nodo que mezclar los pasos, con muchos menos casos.  *)
(* Las historias donde ningun bloque finaliza nada se descartan: el nodo   *)
(* se queda con el genesis como finalizado, no borra nada, y las reglas de *)
(* abajo se cumplen solas.                                                 *)

PasaTurno ==
    /\ etapa = "red" /\ turno < MaxTurno
    /\ turno' = turno + 1
    /\ UNCHANGED <<etapa, arbol, votos, nodo>>

Resumen(V) == {[quien |-> v.quien, turno |-> v.turno, cabeza |-> v.cabeza] :
                  v \in V}

EmpiezaElNodo ==
    /\ etapa = "red" /\ turno = MaxTurno
    /\ \E b \in Bloques : arbol[b].f # 0
    /\ etapa' = "nodo"
    \* Se olvida lo que el nodo no mira, para juntar historias equivalentes.
    /\ votos' = Resumen(votos)
    /\ arbol' = [b \in Bloques |->
                   [arbol[b] EXCEPT !.js = {}, !.votos = Resumen(@)]]
    /\ UNCHANGED <<turno, nodo>>

\* A lo sumo un bloque por turno: no hace falta un proponente tramposo.
\* El padre es cualquier bloque ya creado: el proponente pudo no haber visto
\* los ultimos.
Proponer(p) ==
    /\ etapa = "red" /\ turno > 0
    /\ \A b \in Bloques : T(b) < turno
    /\ \A v \in votos : v.turno < turno
    /\ \E c \in Cuerpos(p, turno) :
         LET n == Cardinality(Bloques)
             s == Post(p, c)
             enlaces == {c[i] : i \in 1..Len(c)}
             dentro == {v \in votos : /\ v.turno < turno
                                      /\ v.cabeza \in arbol[p].rama
                                      /\ <<v.fuente, v.destino>> \in enlaces}
         IN arbol' = [b \in 0..n |->
                IF b < n THEN arbol[b]
                ELSE [turno |-> turno, padre |-> p,
                      rama |-> arbol[p].rama \cup {n},
                      j |-> s.j, f |-> s.f, js |-> s.js, votos |-> dentro]]
    /\ UNCHANGED <<turno, etapa, votos, nodo>>

\* Un voto por validador y por turno. La fuente es el justificado del estado
\* de la cabeza votada, como en produce_attestation_data. La cabeza puede
\* ser cualquier bloque creado: cada validador vio cosas distintas.
\* Con VotosJuntos, en cada turno votan todos lo mismo o no vota nadie; el
\* nodo igual recibe cada voto por separado, en cualquier orden, o nunca.
Votar(S, h) ==
    /\ etapa = "red" /\ turno > 0
    /\ \A v \in votos : v.turno = turno => ~VotosJuntos /\ v.quien \notin S
    /\ IF VotosJuntos THEN S = Validadores ELSE Cardinality(S) = 1
    /\ \E d \in arbol[h].rama :
         /\ T(d) >= T(arbol[h].j)
         /\ votos' = votos \cup
              {[quien |-> q, turno |-> turno, cabeza |-> h,
                fuente |-> arbol[h].j, destino |-> d] : q \in S}
    /\ UNCHANGED <<turno, etapa, arbol, nodo>>

-----------------------------------------------------------------------------
(* El nodo.                                                                *)

\* compute_lmd_ghost_head: peso de un bloque = validadores cuyo ultimo voto
\* tiene por cabeza a ese bloque o a un descendiente.
Peso(b, vis) ==
    Cardinality({q \in Validadores :
                    vis[q] # SinVoto /\ EnRama(b, vis[q].cabeza)})

RECURSIVE Bajar(_, _, _)
Bajar(b, viv, vis) ==
    LET hijos == {h \in viv : h # 0 /\ arbol[h].padre = b}
    IN IF hijos = {} THEN b
       ELSE LET tope == Maximo({Peso(h, vis) : h \in hijos})
                mejores == {h \in hijos : Peso(h, vis) = tope}
            IN Bajar(IF Desempate = "mayor" THEN Maximo(mejores)
                                            ELSE Minimo(mejores), viv, vis)

\* Si el punto de partida no esta entre los vivos, el codigo lo devuelve
\* tal cual.
Cabeza(j, f, viv, vis) ==
    LET inicio == IF Falla = "parteDelFinalizado" THEN f ELSE j
    IN IF inicio \in viv THEN Bajar(inicio, viv, vis) ELSE inicio

\* update_head + update_checkpoints: la finalizacion se toma del estado de la
\* cabeza, aunque sea menor; solo si avanza se podan los bloques vivos.
ActualizarCabeza(j, viv, vis) ==
    LET h  == Cabeza(j, fin, viv, vis)
        fh == arbol[h].f
        f  == IF Falla = "finalizadoMaximo" /\ T(fh) < T(fin) THEN fin ELSE fh
        limite == IF Falla = "podaDeMas" THEN T(j) + 1 ELSE T(f)
    IN /\ cabeza' = h
       /\ jus' = j
       /\ fin' = f
       /\ vivos' = IF T(f) > T(fin) THEN {b \in viv : T(b) >= limite} ELSE viv

TieneEstado(b) == b \in importados /\ T(b) >= corte

Registrar(vis, nuevos) ==
    [q \in Validadores |->
        LET suyos == {v \in nuevos : v.quien = q /\ v.turno > vis[q].turno}
        IN IF suyos = {} THEN vis[q]
           ELSE LET m == CHOOSE v \in suyos :
                             \A w \in suyos : w.turno <= v.turno
                IN [turno |-> m.turno, cabeza |-> m.cabeza]]

\* prune_old_data, al terminar de importar.
NuevoCorte(f, j) ==
    LET base == IF Poda = "prudente" THEN arbol[j].f ELSE f
        c    == (T(base) \div Intervalo) * Intervalo
    IN IF c > corte THEN c ELSE corte

\* get_state busca primero en una memoria de 32 estados, y borrar del disco
\* no la vacia: un estado borrado sigue legible hasta que sale de esa memoria
\* o el nodo reinicia. Con Memoria se supone que sigue legible siempre; sin
\* ella, nunca. La diferencia la encontro la comparacion con trazas.
PadreLegible(b) ==
    LET p == arbol[b].padre
    IN p \in importados /\ (Memoria \/ T(p) >= corte)

\* Lo que el nodo pide para importar. TrazaEleccionDeRama lo compara con lo
\* que acepto y rechazo el codigo real.
PuedeImportar(b) ==
    /\ b \notin importados
    /\ PadreLegible(b)
    /\ T(b) > T(fin)

Importar(b) ==
    /\ etapa = "nodo"
    /\ PuedeImportar(b)
    /\ LET sube == T(arbol[b].j) > T(jus)
           j    == IF sube \/ Falla = "justificadoUltimo"
                   THEN arbol[b].j ELSE jus
           vis  == Registrar(visto, arbol[b].votos)
       IN /\ importados' = importados \cup {b}
          /\ visto' = vis
          /\ ActualizarCabeza(j, vivos \cup {b}, vis)
          /\ corte' = NuevoCorte(fin', j)
    /\ UNCHANGED red

\* validate_attestation_data, en lo que mira del nodo.
VotoAceptable(v) == v.cabeza \in importados /\ EnRama(fin, v.cabeza)

\* Llega un voto por la red y entra en la cuenta.
RecibirVoto(v) ==
    /\ etapa = "nodo"
    /\ VotoAceptable(v)
    /\ v.turno > visto[v.quien].turno
    /\ LET vis == Registrar(visto, {v})
       IN /\ visto' = vis
          /\ ActualizarCabeza(jus, vivos, vis)
    /\ UNCHANGED <<red, importados, corte>>

-----------------------------------------------------------------------------
Genesis == [turno |-> 0, padre |-> 0, rama |-> {0},
            j |-> 0, f |-> 0, js |-> {}, votos |-> {}]

Init ==
    /\ turno = 0 /\ etapa = "red" /\ arbol = [b \in {0} |-> Genesis] /\ votos = {}
    /\ importados = {0} /\ visto = [q \in Validadores |-> SinVoto]
    /\ cabeza = 0 /\ jus = 0 /\ fin = 0
    /\ vivos = {0} /\ corte = 0

Next ==
    \/ PasaTurno
    \/ EmpiezaElNodo
    \/ \E p \in Bloques : Proponer(p)
    \/ \E S \in (SUBSET Validadores) \ {{}}, h \in Bloques : Votar(S, h)
    \/ \E b \in Bloques : Importar(b)
    \/ \E v \in votos : RecibirVoto(v)

Spec == Init /\ [][Next]_vars

Simetria == Permutations(Validadores)

-----------------------------------------------------------------------------
(* Reglas: lo que nunca deberia romperse.                                  *)

TipoOK ==
    /\ turno \in 0..MaxTurno
    /\ importados \subseteq Bloques /\ vivos \subseteq importados
    /\ {cabeza, jus, fin} \subseteq importados

\* Comentario de validate_attestation_data: el finalizado guardado "is always
\* an ancestor of the head".
FinalizadoEnRamaDeCabeza == EnRama(fin, cabeza)

CabezaDesciendeDeJustificado == EnRama(jus, cabeza)

FinalizadoNoPasaJustificado == T(fin) <= T(jus)

\* El justificado es el punto de partida: si se podara, el nodo quedaria fijo.
JustificadoSigueVivo == jus \in vivos

CabezaConEstado      == TieneEstado(cabeza)
JustificadoConEstado == TieneEstado(jus)

\* verify_anchor_states (al reiniciar) y get_latest_finalized_state piden el
\* estado del finalizado.
FinalizadoConEstado  == TieneEstado(fin)

JustificadoNoBaja == [][T(jus') >= T(jus)]_vars
FinalizadoNoBaja  == [][T(fin') >= T(fin)]_vars
=============================================================================
