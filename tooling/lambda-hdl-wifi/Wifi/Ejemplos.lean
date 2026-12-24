import Wifi.Especificacion

/-!
# Los ejemplos, con numeros que vienen de afuera

Hasta aca todo se demostro contra nuestras propias definiciones. Falta ver que
esas definiciones son las de WiFi y no otras parecidas. Para eso se comparan
con tres cosas que no escribimos nosotros:

1. **La secuencia de 127 bits de la norma.** La norma de WiFi (IEEE 802.11, la
   parte de OFDM) dice que su mezclador, arrancando con los 7 bits en uno, da
   una secuencia de 127 bits que despues se repite, y la escribe entera.
2. **La trama de ejemplo de la norma.** El anexo de la norma trae un ejemplo
   resuelto: un mensaje de 100 bytes cuyos ultimos 4 son el control de
   errores. Aca estan los primeros 96 y se calcula el control.
3. **Dos valores conocidos del control.** El de una trama corta de WiFi (un
   aviso de "recibido", que se llama ACK) y el de la prueba clasica de este
   control: el texto `123456789`. En el recorrido se comparan ademas con lo
   que da la funcion `crc32` de Python.

Las cuentas las hace el nucleo de Lean (`decide +kernel`): son teoremas, no
corridas.
-/

namespace Wifi

/-! ## El mezclador -/

/-- La secuencia que escribe la norma para el mezclador que arranca con sus 7
    bits en uno. Son 127 bits; despues se repite. -/
def secuenciaDeLaNorma : List Nat := [
  0, 0, 0, 0, 1, 1, 1, 0,
  1, 1, 1, 1, 0, 0, 1, 0,
  1, 1, 0, 0, 1, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 1, 0, 0, 1, 1, 0,
  0, 0, 1, 0, 1, 1, 1, 0,
  1, 0, 1, 1, 0, 1, 1, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  1, 1, 0, 1, 0, 1, 0, 0,
  1, 1, 1, 0, 0, 1, 1, 1,
  1, 0, 1, 1, 0, 1, 0, 0,
  0, 0, 1, 0, 1, 0, 1, 0,
  1, 1, 1, 1, 1, 0, 1, 0,
  0, 1, 0, 1, 0, 0, 0, 1,
  1, 0, 1, 1, 1, 0, 0, 0,
  1, 1, 1, 1, 1, 1, 1 ]

/-- **Nuestro mezclador da la secuencia de la norma.** -/
theorem secuencia_de_la_norma :
    (List.range 127).map (fun j => if secuencia (0x7F#7) j then 1 else 0) =
      secuenciaDeLaNorma := by decide +kernel

/-- Y despues de 127 pasos el mezclador vuelve a estar como al principio. -/
theorem mezclador_da_la_vuelta : avanzaN 127 (0x7F#7) = 0x7F#7 := by decide +kernel

/-! ## El control de errores -/

/-- Una trama corta de WiFi: un aviso de "recibido" (ACK). Son 10 bytes: 2 que
    dicen que clase de trama es, 2 de duracion y 6 con la direccion de a quien
    va (aca, una direccion inventada). -/
def ack : List (BitVec 8) :=
  [0xD4, 0x00, 0x00, 0x00, 0x00, 0x11, 0x22, 0x33, 0x44, 0x55]

/-- El control del ACK. Por el aire va empezando por el byte de menos peso:
    `71 ea f2 4b`. -/
theorem control_del_ack : fcsDe ack = 0x4BF2EA71#32 := by decide +kernel

/-- El texto `123456789`, la prueba clasica de este control. -/
def nueveDigitos : List (BitVec 8) :=
  [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]

theorem control_de_los_nueve_digitos : fcsDe nueveDigitos = 0xCBF43926#32 := by
  decide +kernel

/-- Los primeros 96 bytes del mensaje de ejemplo del anexo de la norma: 24 de
    cabecera y 72 de un texto. En el anexo siguen los 4 del control:
    `67 33 21 b6`. -/
def mensajeDeLaNorma : List (BitVec 8) := [
  0x04, 0x02, 0x00, 0x2E, 0x00, 0x60, 0x08, 0xCD, 0x37, 0xA6, 0x00, 0x20,
  0xD6, 0x01, 0x3C, 0xF1, 0x00, 0x60, 0x08, 0xAD, 0x3B, 0xAF, 0x00, 0x00,
  0x4A, 0x6F, 0x79, 0x2C, 0x20, 0x62, 0x72, 0x69, 0x67, 0x68, 0x74, 0x20,
  0x73, 0x70, 0x61, 0x72, 0x6B, 0x20, 0x6F, 0x66, 0x20, 0x64, 0x69, 0x76,
  0x69, 0x6E, 0x69, 0x74, 0x79, 0x2C, 0x0A, 0x44, 0x61, 0x75, 0x67, 0x68,
  0x74, 0x65, 0x72, 0x20, 0x6F, 0x66, 0x20, 0x45, 0x6C, 0x79, 0x73, 0x69,
  0x75, 0x6D, 0x2C, 0x0A, 0x46, 0x69, 0x72, 0x65, 0x2D, 0x69, 0x6E, 0x73,
  0x69, 0x72, 0x65, 0x64, 0x20, 0x77, 0x65, 0x20, 0x74, 0x72, 0x65, 0x61 ]

/-- **Nuestro control da el del ejemplo de la norma.** Por el aire va
    empezando por el byte de menos peso: `67 33 21 b6`. -/
theorem control_del_mensaje_de_la_norma : fcsDe mensajeDeLaNorma = 0xB6213367#32 := by
  decide +kernel

/-- Con el control correcto al final, la cuenta da `residuo`. Es el caso
    particular, para el ACK, del teorema `trama_entera_da_el_residuo`. -/
theorem ack_con_su_control_da_el_residuo :
    crcHasta (conFcs (bitsDe ack) 80) (80 + 32) = residuo := by decide +kernel

end Wifi
