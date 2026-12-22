import Generacion.Blake2s

/-!
Programa `generar_blake2s`: solo la mezcla de BLAKE2s. Es el que usa el
recorrido en Docker. Si algo falla, termina con codigo distinto de cero.
-/

def main : IO UInt32 := generarBlake2s
