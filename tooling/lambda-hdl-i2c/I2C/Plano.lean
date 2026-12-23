import I2C.Circuitos
import LambdaHDL.Core.AutoPipeline

/-!
# El bus escrito en un solo modulo, para Z3

**Para que sirve.** Z3 es un programa que busca, entre todos los casos posibles,
alguno en que una afirmacion falle. lambda-hdl le arma los pedidos. Para un
modulo solo lo hace bien. Para un diseno con piezas adentro (`emitDesignBMC` y
sus parientes) ordena las piezas **enteras**: primero una, despues la otra. En
este bus eso no se puede: el controlador necesita lo que saca el periferico, y
el periferico necesita lo que saca el controlador. lambda-hdl lo toma por un
lazo y se niega a generar el pedido. No hay tal lazo: lo que saca cada punta
depende solo de sus registros, y por eso el chequeador, el simulador y los
generadores de Verilog y FIRRTL de lambda-hdl aceptan la misma caja.

La salida que usamos: escribir **el mismo bus en un solo modulo**, sin piezas
adentro. `aplanar` lo hace solo, a partir de la caja:

- cada registro de una pieza pasa arriba con el nombre de la pieza adelante
  (`ocupado` del controlador `u_c` pasa a ser `u_c_ocupado`),
- cada salida de una pieza pasa a ser un cable con el nombre que ya tenia vista
  desde arriba (`u_c_scl`),
- cada entrada de una pieza pasa a ser un cable con lo que la caja le conectaba,
- las reglas y las afirmaciones de cada pieza se copian con los nombres cambiados.

Para cambiar los nombres dentro de una expresion se usa una funcion que
lambda-hdl ya trae: `AutoPipeline.substRefs`.

**Que NO se demuestra aca.** Que el modulo plano se comporta igual que la caja
no es un teorema: se comprueba simulando los dos (`Generar.lean`) y con un
pedido a Z3 que compara el modulo plano contra la traza de la caja. Los
teoremas de `TeoremasBus.lean` hablan de la caja, que es la que se traduce a
Verilog. El modulo plano se usa solamente para los pedidos a Z3.
-/

namespace I2C

open LambdaHDL

/-- El nombre de una pieza del hijo `inst` vista desde el modulo de arriba. Es
    la regla con la que lambda-hdl nombra las salidas de un submodulo:
    `u_c` y `scl` dan `u_c_scl`. -/
def nombreEn (inst nombre : String) : String := s!"{inst}_{nombre}"

/-- Escribe en un solo modulo, llamado `nombre`, lo mismo que `m` con sus
    piezas. Sirve para un solo nivel de piezas, y para piezas sin cables,
    memorias ni piezas propias, cuyas salidas dependen solo de sus registros.
    Es el caso de este bus. -/
def aplanar (buscar : String → Option HModule) (m : HModule) (nombre : String) : HModule :=
  let hijos : List (SubModInst × HModule) :=
    m.submods.filterMap fun s => (buscar s.moduleName).map fun h => (s, h)
  let ren (s : SubModInst) {t : HType} (e : HExpr t) : HExpr t :=
    AutoPipeline.substRefs (nombreEn s.instName) e
  { m with
    name := nombre
    submods := []
    regs := m.regs ++ hijos.flatMap fun (s, h) =>
      h.regs.map fun r => { r with name := nombreEn s.instName r.name }
    -- Primero las salidas de las piezas (dependen solo de registros) y despues
    -- sus entradas (dependen de esas salidas y de las entradas de arriba).
    wires := m.wires
      ++ (hijos.flatMap fun (s, h) => h.outputs.map fun o =>
            ({ name := nombreEn s.instName o.name, ty := o.ty, expr := ren s o.expr } : WireDecl))
      ++ (hijos.flatMap fun (s, _) => s.inWires.map fun w =>
            ({ name := nombreEn s.instName w.portName, ty := w.ty, expr := w.expr } : WireDecl))
    rules := m.rules ++ hijos.flatMap fun (s, h) => h.rules.map fun r =>
      { r with
        name := nombreEn s.instName r.name
        guard := ren s r.guard
        updates := r.updates.map fun u =>
          match u with
          | .setReg n ty v => .setReg (nombreEn s.instName n) ty (ren s v)
          | .setVecElem n k iw hn el idx v =>
            .setVecElem (nombreEn s.instName n) k iw hn el (ren s idx) (ren s v) }
    asserts := m.asserts ++ hijos.flatMap fun (s, h) => h.asserts.map fun a =>
      { a with name := nombreEn s.instName a.name, cond := ren s a.cond }
    covers := m.covers ++ hijos.flatMap fun (s, h) => h.covers.map fun c =>
      { c with name := nombreEn s.instName c.name, cond := ren s c.cond } }

/-- El bus completo en un solo modulo: 19 registros y 27 reglas. -/
def busPlano : HModule := aplanar disenioBus.findModule bus "BusPlano"

/-- El diseno con el bus plano solo. -/
def disenioPlano : HDesign := { top := "BusPlano", modules := [busPlano] }

end I2C
