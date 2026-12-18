------------------------ MODULE TrazaEleccionDeRama ------------------------
(***************************************************************************)
(* Compara el modelo con corridas del codigo real.                         *)
(*                                                                         *)
(* trazas.rs arma historias al azar, se las entrega a un nodo real de      *)
(* ethlambda y anota, despues de cada entrega, si el nodo la acepto y que  *)
(* cabeza, justificado, finalizado y corte de estados le quedaron. Aca se  *)
(* le hace dar al modelo los mismos pasos, uno por uno. Una traza se       *)
(* acepta si en cada paso el modelo acepta y rechaza lo mismo que el       *)
(* codigo y termina con los mismos cuatro valores.                         *)
(*                                                                         *)
(* Trazas.tla lo escribe validar-trazas.sh: una traza por historia, con    *)
(*   bloques  todos los bloques de la historia, numerados por raiz de      *)
(*            menor a mayor (el genesis es el 0 y no figura). De cada uno: *)
(*            turno, padre, que justifica y finaliza su estado, y los      *)
(*            votos que lleva adentro                                      *)
(*   eventos  lo que recibio el nodo, en orden, con lo que le quedo        *)
(***************************************************************************)
EXTENDS EleccionDeRama, Trazas

VARIABLES
    n,    \* que traza se esta siguiendo
    i,    \* cuantos eventos de esa traza ya se siguieron
    mal   \* el modelo no pudo dar el paso que dio el codigo

todo == <<vars, n, i, mal>>

-----------------------------------------------------------------------------
(* El arbol de bloques de una traza, en la forma que usa el modelo.        *)

RECURSIVE RamaDe(_, _)
RamaDe(k, b) ==
    IF b = 0 THEN {0} ELSE {b} \cup RamaDe(k, Trazas[k].bloques[b].padre)

\* Un voto dentro de un bloque lo firman varios: se cuenta uno por firmante.
VotosDelCuerpo(c) ==
    UNION {{[quien |-> q, turno |-> c[x].turno, cabeza |-> c[x].cabeza] :
                q \in c[x].quienes} : x \in DOMAIN c}

ArbolDe(k) ==
    [b \in 0..Len(Trazas[k].bloques) |->
        IF b = 0 THEN Genesis
        ELSE LET B == Trazas[k].bloques[b]
             IN [turno |-> B.turno, padre |-> B.padre, rama |-> RamaDe(k, b),
                 j |-> B.j, f |-> B.f, js |-> {},
                 votos |-> VotosDelCuerpo(B.cuerpo)]]

VotoDe(e) == [quien |-> e.quien, turno |-> e.turno, cabeza |-> e.cabeza]

VotosSueltos(k) ==
    LET E == Trazas[k].eventos
    IN {VotoDe(E[x]) : x \in {y \in DOMAIN E : E[y].tipo = "voto"}}

InitTraza ==
    /\ n \in DOMAIN Trazas /\ i = 0 /\ mal = FALSE
    /\ turno = MaxTurno /\ etapa = "nodo"
    /\ arbol = ArbolDe(n) /\ votos = VotosSueltos(n)
    /\ importados = {0} /\ visto = [q \in Validadores |-> SinVoto]
    /\ cabeza = 0 /\ jus = 0 /\ fin = 0
    /\ vivos = {0} /\ corte = 0

-----------------------------------------------------------------------------
(* Un paso: el evento que sigue en la traza.                               *)

\* Bloque aceptado: el modelo tiene que poder importarlo. Rechazado: no.
PasoBloque(e) ==
    IF e.ok THEN Importar(e.b)
    ELSE ~PuedeImportar(e.b) /\ UNCHANGED vars

\* Voto aceptado: tiene que ser aceptable para el modelo; si ademas es mas
\* nuevo que el que habia de ese validador, entra en la cuenta. El codigo
\* acepta tambien los que no son mas nuevos, y no cambian nada.
PasoVoto(e) ==
    LET v == VotoDe(e)
    IN /\ e.ok <=> VotoAceptable(v)
       /\ IF e.ok /\ v.turno > visto[v.quien].turno
          THEN RecibirVoto(v) ELSE UNCHANGED vars

Paso ==
    /\ ~mal /\ i < Len(Trazas[n].eventos)
    /\ LET e == Trazas[n].eventos[i + 1]
       IN /\ IF e.tipo = "bloque" THEN PasoBloque(e) ELSE PasoVoto(e)
          \* Al nodo real le quedo lo mismo que al modelo.
          /\ cabeza' = e.cab /\ jus' = e.jus /\ fin' = e.fin
          /\ corte' = e.corte
    /\ i' = i + 1
    /\ UNCHANGED <<n, mal>>

\* El modelo no puede seguir al codigo: se avisa en que traza y en que evento.
Rechazo ==
    /\ ~mal /\ i < Len(Trazas[n].eventos)
    /\ ~ENABLED Paso
    /\ PrintT(<<"RECHAZADA", n, i + 1>>)
    /\ mal' = TRUE
    /\ UNCHANGED <<vars, n, i>>

SpecTrazaEleccionDeRama == InitTraza /\ [][Paso \/ Rechazo]_todo

-----------------------------------------------------------------------------
(* La funcion de transicion del modelo contra la del codigo: aplicando al  *)
(* cuerpo de cada bloque los enlaces del modelo, tiene que quedar          *)
(* justificado y finalizado lo mismo que calculo el codigo.                *)
(* El modelo trata cada voto de un cuerpo como un enlace con 2/3: por eso  *)
(* se pide que cada uno traiga esa cantidad de firmas.                     *)

RECURSIVE AplicarTodos(_, _, _)
AplicarTodos(s, c, x) ==
    IF x > Len(c) THEN s
    ELSE AplicarTodos(AplicarEnlace(s, <<c[x].fuente, c[x].destino>>), c, x + 1)

RECURSIVE EstadoModelo(_)
EstadoModelo(b) ==
    IF b = 0 THEN [j |-> 0, f |-> 0, js |-> {}]
    ELSE LET B == Trazas[n].bloques[b]
         IN AplicarTodos(EstadoModelo(B.padre), B.cuerpo, 1)

\* Se mira una vez por traza, al empezar.
TransicionCoincide ==
    i = 0 => \A b \in 1..Len(Trazas[n].bloques) :
        /\ \A x \in DOMAIN Trazas[n].bloques[b].cuerpo :
               Quorum(Trazas[n].bloques[b].cuerpo[x].quienes)
        /\ EstadoModelo(b).j = arbol[b].j
        /\ EstadoModelo(b).f = arbol[b].f

NingunaRechazada == ~mal
=============================================================================
