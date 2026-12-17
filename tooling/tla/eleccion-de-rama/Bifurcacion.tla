----------------------------- MODULE Bifurcacion -----------------------------
(***************************************************************************)
(* Una historia fija de cinco turnos, con todos los ordenes de llegada.    *)
(*                                                                         *)
(*     0 --- 1 --- 2 --- 3      el 3 finaliza el 1 y justifica el 2        *)
(*      \                                                                  *)
(*       4 --- 5                el 5 justifica el 4; no finaliza nada      *)
(*                                                                         *)
(* Para que exista hacen falta votos contradictorios de 1/3 o mas de los   *)
(* validadores: los que votaron 1 -> 2 votan despues 0 -> 4, que lo        *)
(* encierra. Es el caso de la prueba de leanSpec                           *)
(* test_losing_fork_higher_finalized_does_not_latch.                       *)
(* EleccionDeRama con 4 turnos no llega a esta historia.                   *)
(***************************************************************************)
EXTENDS EleccionDeRama

VotosDe(t, h) ==
    {[quien |-> q, turno |-> t, cabeza |-> h] : q \in Validadores}

B(t, p, r, j, f, v) ==
    [turno |-> t, padre |-> p, rama |-> r, j |-> j, f |-> f,
     js |-> {}, votos |-> v]

InitBifurcacion ==
    /\ turno = MaxTurno /\ etapa = "nodo"
    /\ arbol = [b \in 0..5 |->
         CASE b = 0 -> Genesis
           [] b = 1 -> B(1, 0, {0, 1}, 0, 0, {})
           [] b = 2 -> B(2, 1, {0, 1, 2}, 1, 0, VotosDe(1, 1))
           [] b = 3 -> B(3, 2, {0, 1, 2, 3}, 2, 1, VotosDe(2, 2))
           [] b = 4 -> B(4, 0, {0, 4}, 0, 0, {})
           [] b = 5 -> B(5, 4, {0, 4, 5}, 4, 0, VotosDe(4, 4))]
    /\ votos = VotosDe(1, 1) \cup VotosDe(2, 2) \cup VotosDe(4, 4)
    /\ importados = {0} /\ visto = [q \in Validadores |-> SinVoto]
    /\ cabeza = 0 /\ jus = 0 /\ fin = 0 /\ vivos = {0} /\ corte = 0

SpecBifurcacion == InitBifurcacion /\ [][Next]_vars
=============================================================================
