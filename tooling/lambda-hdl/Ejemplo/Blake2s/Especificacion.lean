/-!
# BLAKE2s, escrito como funciones comunes de Lean

Esto NO es un circuito. Es la especificacion: que tiene que dar el hash,
siguiendo el RFC 7693. Sirve de vara para medir el circuito.

Solo cubre mensajes de hasta 64 bytes (un bloque), sin clave y con salida de
32 bytes. Alcanza para comparar con los valores oficiales.

La pieza que despues va a hardware es `G`, la funcion de mezcla: BLAKE2s la
llama 80 veces por bloque (8 por ronda, 10 rondas).
-/

namespace Ejemplo.Blake2s

/-- Una palabra de 32 bits. -/
abbrev Palabra := BitVec 32

/-- Girar a la derecha, como lo define el RFC: `(x >> n) | (x << (32 - n))`. -/
def girar (x : Palabra) (n : Nat) : Palabra := x >>> n ||| x <<< (32 - n)

/-- **La funcion de mezcla `G`** (RFC 7693, seccion 3.1). Mezcla cuatro
    palabras del estado con dos del mensaje. -/
def G (a b c d x y : Palabra) : Palabra × Palabra × Palabra × Palabra :=
  let a := a + b + x
  let d := girar (d ^^^ a) 16
  let c := c + d
  let b := girar (b ^^^ c) 12
  let a := a + b + y
  let d := girar (d ^^^ a) 8
  let c := c + d
  let b := girar (b ^^^ c) 7
  (a, b, c, d)

/-- El tipo de una funcion de mezcla. El hash recibe cual usar: asi el mismo
    codigo corre con `G` o con el circuito simulado. -/
abbrev Mezcla := Palabra → Palabra → Palabra → Palabra → Palabra → Palabra →
  Palabra × Palabra × Palabra × Palabra

/-- Constantes iniciales (RFC 7693, seccion 2.6). -/
def iv : Array Palabra :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- En que orden se usan las palabras del mensaje en cada ronda (seccion 2.7). -/
def sigma : Array (Array Nat) :=
  #[#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

/-- Aplica la mezcla a las posiciones `ia ib ic id` del estado. -/
def mezclar (g : Mezcla) (v : Array Palabra) (ia ib ic id : Nat) (x y : Palabra) :
    Array Palabra :=
  let (a, b, c, d) := g v[ia]! v[ib]! v[ic]! v[id]! x y
  (((v.set! ia a).set! ib b).set! ic c).set! id d

/-- Una ronda: cuatro mezclas por columnas y cuatro por diagonales. -/
def ronda (g : Mezcla) (m : Array Palabra) (v : Array Palabra) (r : Nat) :
    Array Palabra :=
  let s := sigma[r]!
  let v := mezclar g v 0 4 8 12 m[s[0]!]! m[s[1]!]!
  let v := mezclar g v 1 5 9 13 m[s[2]!]! m[s[3]!]!
  let v := mezclar g v 2 6 10 14 m[s[4]!]! m[s[5]!]!
  let v := mezclar g v 3 7 11 15 m[s[6]!]! m[s[7]!]!
  let v := mezclar g v 0 5 10 15 m[s[8]!]! m[s[9]!]!
  let v := mezclar g v 1 6 11 12 m[s[10]!]! m[s[11]!]!
  let v := mezclar g v 2 7 8 13 m[s[12]!]! m[s[13]!]!
  mezclar g v 3 4 9 14 m[s[14]!]! m[s[15]!]!

/-- La funcion de compresion `F` para el ultimo (y unico) bloque. `largo` es
    la cantidad de bytes del mensaje. -/
def comprimir (g : Mezcla) (h m : Array Palabra) (largo : Nat) : Array Palabra :=
  let v := h ++ iv
  let v := v.set! 12 (v[12]! ^^^ BitVec.ofNat 32 largo)
  let v := v.set! 14 (~~~ v[14]!)
  let v := (List.range 10).foldl (ronda g m) v
  (Array.range 8).map fun i => h[i]! ^^^ v[i]! ^^^ v[i + 8]!

/-- Arma una palabra con cuatro bytes, el menos significativo primero. -/
def palabraDe (bs : Array UInt8) (i : Nat) : Palabra :=
  let b (k : Nat) : Nat := (bs.getD (4 * i + k) 0).toNat
  BitVec.ofNat 32 (b 0 + b 1 * 256 + b 2 * 65536 + b 3 * 16777216)

/-- Dos digitos hexadecimales de un byte. -/
def hexDeByte (n : Nat) : String :=
  let d (k : Nat) : Char := "0123456789abcdef".toList.getD k '0'
  String.ofList [d (n / 16), d (n % 16)]

/-- Una palabra como texto hexadecimal, el byte menos significativo primero. -/
def hexDePalabra (w : Palabra) : String :=
  String.join ((List.range 4).map fun k => hexDeByte (w.toNat / 256 ^ k % 256))

/-- **BLAKE2s-256** de un mensaje de hasta 64 bytes, como texto hexadecimal,
    usando la mezcla `g`. -/
def hash (g : Mezcla) (mensaje : ByteArray) : String :=
  let m := (Array.range 16).map (palabraDe mensaje.data)
  -- Parametros: salida de 32 bytes, sin clave (RFC 7693, seccion 3.2).
  let h := iv.set! 0 (iv[0]! ^^^ 0x01010020)
  String.join ((comprimir g h m mensaje.size).toList.map hexDePalabra)

end Ejemplo.Blake2s
