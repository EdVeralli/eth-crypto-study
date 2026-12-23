# Reescribe un pedido para Z3 de los que arma lambda-hdl, sin cambiar lo que
# pregunta. Cada definicion anidada
#     (define-fun NOMBRE () TIPO EXPRESION)
# pasa a ser una declaracion y una ecuacion:
#     (declare-const NOMBRE TIPO)
#     (assert (= NOMBRE EXPRESION))
# Dicen lo mismo. Se usa asi:
#     sed -E -f herramientas/a_ecuaciones.sed pedido.smt2 > pedido_ecuaciones.smt2
# Sirve para mostrar que el Z3 viejo (4.8.12) se traba con la primera forma y
# no con la segunda. Ver el paso de Z3 en herramientas/recorrido.sh.
s/^\(define-fun ([^ ]+) \(\) (Bool|\(_ BitVec [0-9]+\)) (.*)\)$/(declare-const \1 \2)\n(assert (= \1 \3))/
