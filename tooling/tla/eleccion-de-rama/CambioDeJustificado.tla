------------------------ MODULE CambioDeJustificado ------------------------
(***************************************************************************)
(* El caso que la poda prudente no cubre: el justificado pasa a una rama   *)
(* que finalizo menos.                                                     *)
(*                                                                         *)
(*     0 --- 1 --- 2 --- 4 --- 5        rama X                             *)
(*                  \                                                      *)
(*                   3 --- 6 --- 7      rama Y                             *)
(*                                                                         *)
(* Los validadores votan por X, despues por Y, vuelven a X y terminan en   *)
(* Y. Cada uno vota una vez por turno, y ningun voto encierra a otro.      *)
(*                                                                         *)
(*   turno   voto      queda en el bloque                                  *)
(*     1     0 -> 1    2          justifica el 1                           *)
(*     2     1 -> 2    4  (X)     justifica el 2, finaliza el 1            *)
(*     3     1 -> 3    6  (Y)     justifica el 3                           *)
(*     4     2 -> 4    5  (X)     justifica el 4                           *)
(*     6     3 -> 6    7  (Y)     justifica el 6                           *)
(*                                                                         *)
(* La rama Y nunca finaliza nada: entre la fuente y el destino de sus      *)
(* votos siempre queda un turno que se podia justificar.                   *)
(*                                                                         *)
(* La historia la arman las reglas de EleccionDeRama; aca solo se dice que *)
(* camino seguir (Guion). El nodo la recibe en cualquier orden.            *)
(***************************************************************************)
EXTENDS EleccionDeRama

Padre  == <<0, 1, 2, 2, 4, 3, 6>>   \* el bloque del turno t nace de Padre[t]
VotaEn == {1, 2, 3, 4, 6}

\* Como hay un bloque por turno, el bloque del turno t es el numero t.
TurnoCompleto ==
    /\ turno \in Bloques
    /\ turno \in VotaEn => \E v \in votos : v.turno = turno

NextCambioDeJustificado ==
    \/ TurnoCompleto /\ PasaTurno
    \/ TurnoCompleto /\ EmpiezaElNodo
    \/ turno > 0 /\ Proponer(Padre[turno])
    \/ turno \in VotaEn /\ turno \in Bloques /\ Votar(Validadores, turno)
    \/ \E b \in Bloques : Importar(b)
    \/ \E v \in votos : RecibirVoto(v)

SpecCambioDeJustificado == Init /\ [][NextCambioDeJustificado]_vars

\* Lo que cada bloque deja justificado y finalizado, y votos cuyo destino es
\* el bloque votado. Corta las demas historias mientras se arman.
J == <<0, 1, 1, 2, 4, 3, 6>>
F == <<0, 0, 0, 1, 1, 0, 0>>
EnGuion ==
    /\ \A b \in Bloques \ {0} : arbol[b].j = J[b] /\ arbol[b].f = F[b]
    /\ \A v \in votos : v.destino = v.cabeza
Guion == etapa = "red" => EnGuion

\* Ningun validador emite un voto que encierre a otro suyo: fuente anterior
\* y destino posterior. TLC tambien mira los estados que el guion descarta,
\* por eso la regla se limita a los que lo siguen.
SinEncierre ==
    (etapa = "red" /\ EnGuion) =>
        \A v, w \in votos :
            v.quien = w.quien =>
                ~(T(v.fuente) < T(w.fuente) /\ T(w.destino) < T(v.destino))

\* Para comprobar que la historia del guion existe: tiene que romperse.
HistoriaInalcanzable == etapa = "red"
=============================================================================
