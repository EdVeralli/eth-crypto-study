//! `MapaVotos`: el mapa de votos como lista de pares.
//!
//! ESTO NO ES CODIGO DE ETHLAMBDA, y es el cambio mas grande que la propuesta
//! les pide.
//!
//! POR QUE. En el original, `justifications` es un `HashMap<H256, Vec<bool>>`.
//! La STF lo RECORRE en tres lugares (`retain`, `keys`, indexacion), y recorrer
//! un `HashMap` necesita un iterador -- que es justo lo que Aeneas no traduce.
//! Con indices no se puede: un `HashMap` no tiene orden.
//!
//! QUE CUESTA. La busqueda de una clave pasa de constante a lineal, y `sin` y
//! `filtrado` reconstruyen el mapa en vez de sacar una entrada. Lo que NO es
//! cuadratico, mientras las raices pendientes del estado vengan en orden (y la
//! STF siempre las escribe en orden): armar el mapa desde el estado
//! (`construir_mapa_de_votos`, en stf.rs, agrega sin buscar) y volver a
//! escribirlo (`posiciones_de`). Con las raices del estado desordenadas, que
//! es un estado que la STF no escribe, las dos cosas y el ordenamiento por
//! insercion vuelven a ser cuadraticos. Las mediciones, contra el original,
//! estan en PROPUESTA.md.
//!
//! QUE NO CAMBIA. `root_to_slot` sigue siendo un `HashMap`: se construye con
//! hasta 262.144 entradas y solo se consulta con `get`, nunca se recorre. Ahi
//! una lista de pares seria cuadratica y no se justifica. Del lado de Lean
//! alcanza con modelar `new`, `insert` y `get`, que no llevan closures.

use crate::tipos::H256;

/// Mapa de raiz a lista de votos, como dos vectores paralelos.
///
/// Paralelos y no un `Vec<(H256, Vec<bool>)>` a proposito: menos destructuracion
/// de tuplas, que es una cosa menos que la cadena de herramientas tiene que
/// digerir.
#[derive(Clone, PartialEq)]
pub struct MapaVotos {
    claves: Vec<H256>,
    valores: Vec<Vec<bool>>,
}

impl MapaVotos {
    pub fn nuevo() -> Self {
        Self {
            claves: Vec::new(),
            valores: Vec::new(),
        }
    }

    pub fn largo(&self) -> usize {
        self.claves.len()
    }

    pub fn vacio(&self) -> bool {
        self.claves.is_empty()
    }

    /// La clave `i`, POR COPIA.
    ///
    /// Devuelve `H256` y no `&H256` a proposito. Ligar una referencia sacada
    /// de una coleccion adentro de un loop que ademas muta otra coleccion hace
    /// fallar a Aeneas con "Internal error". Por separado cada cosa pasa; las
    /// dos juntas no.
    pub fn clave(&self, i: usize) -> H256 {
        match self.claves.get(i) {
            Some(c) => *c,
            None => H256::ZERO,
        }
    }

    /// Los votos de la entrada `i`, por copia. Mismo motivo.
    pub fn votos(&self, i: usize) -> Vec<bool> {
        match self.valores.get(i) {
            Some(v) => v.clone(),
            None => Vec::new(),
        }
    }

    /// `true` si la clave de la posicion `p` es `k`.
    pub fn clave_es(&self, p: usize, k: &H256) -> bool {
        match self.claves.get(p) {
            Some(c) => c == k,
            None => false,
        }
    }

    /// Busqueda lineal: la primera posicion donde esta la clave. Corta apenas
    /// la encuentra. Cuando la clave no esta recorre todo, y ese es el costo
    /// de haber dejado el `HashMap`.
    ///
    /// La comparacion va en `clave_es` y no aca adentro: con el corte en la
    /// condicion del `while`, ligar el `Some(c)` de un `.get()` adentro del
    /// loop hace fallar a Aeneas con "Internal error".
    pub fn posicion(&self, k: &H256) -> Option<usize> {
        let mut i = 0;
        let mut encontrado: Option<usize> = None;
        while encontrado.is_none() && i < self.claves.len() {
            if self.clave_es(i, k) {
                encontrado = Some(i);
            }
            i += 1;
        }
        encontrado
    }

    /// La posicion de cada una de las claves `buscadas`, en el orden en que
    /// vienen: lo mismo que llamar a `posicion` con cada una.
    ///
    /// Existe por el costo. Buscar una por una es una pasada entera del mapa
    /// por clave. Aca se prueba primero una posicion, la `pista`, que avanza
    /// cada vez que acierta; solo si falla se busca de punta a punta. El mapa
    /// tiene las raices que venian del estado en el orden del estado, que es
    /// creciente, y al final las que agrego este bloque. Cuando `buscadas`
    /// son las claves ordenadas, la pista acierta con todas las que venian del
    /// estado, y se busca de punta a punta solo por las nuevas.
    ///
    /// Si el mapa no repite claves da lo mismo que `posicion`, con cualquier
    /// orden. Y no las repite: `poner` y `poner_si_falta` buscan antes de
    /// agregar, y `agregar` se usa solo con claves en orden creciente.
    pub fn posiciones_de(&self, buscadas: &Vec<H256>) -> Vec<Option<usize>> {
        let mut salida: Vec<Option<usize>> = Vec::new();
        let mut pista = 0usize;
        for i in 0..buscadas.len() {
            let k = raiz_de(buscadas, i);
            if self.clave_es(pista, &k) {
                salida.push(Some(pista));
                pista += 1;
            } else {
                salida.push(self.posicion(&k));
            }
        }
        salida
    }

    /// Agrega la clave con esos votos al final, SIN buscar si ya estaba. El
    /// que llama tiene que saber que no esta: `construir_mapa_directo` lo sabe
    /// porque las claves le llegan en orden estrictamente creciente.
    pub fn agregar(&mut self, k: H256, v: Vec<bool>) {
        self.claves.push(k);
        self.valores.push(v);
    }

    /// `true` si la clave de la posicion `p` es menor que `k`.
    pub fn clave_menor_que(&self, p: usize, k: &H256) -> bool {
        match self.claves.get(p) {
            Some(c) => c < k,
            None => false,
        }
    }

    /// Pone la clave mirando solo la ultima del mapa, SIN buscar. Sirve para
    /// armar el mapa cuando las claves llegan en orden no decreciente:
    ///
    /// - si el mapa esta vacio o su ultima clave es menor que `k`, la agrega
    ///   al final;
    /// - si su ultima clave es `k`, le reemplaza los votos, igual que
    ///   `HashMap::insert`;
    /// - si su ultima clave es mayor que `k`, no hace nada. Con las claves
    ///   llegando en orden no pasa.
    ///
    /// Asi las claves del mapa quedan en orden estrictamente creciente,
    /// lleguen como lleguen: nunca se repiten.
    pub fn poner_al_final(&mut self, k: H256, v: Vec<bool>) {
        let n = self.claves.len();
        if n == 0 {
            self.claves.push(k);
            self.valores.push(v);
        } else if self.clave_menor_que(n - 1, &k) {
            self.claves.push(k);
            self.valores.push(v);
        } else if self.clave_es(n - 1, &k) {
            match self.valores.get_mut(n - 1) {
                Some(x) => *x = v,
                None => {}
            }
        }
    }

    /// Agrega la clave con esos votos si no estaba. Si estaba, no la toca.
    /// Devuelve su posicion.
    pub fn poner_si_falta(&mut self, k: H256, v: Vec<bool>) -> usize {
        match self.posicion(&k) {
            Some(p) => p,
            None => {
                self.claves.push(k);
                self.valores.push(v);
                self.claves.len() - 1
            }
        }
    }

    /// Pone la clave con esos votos. Si ya estaba, le reemplaza los votos: lo
    /// mismo que `HashMap::insert`. Es lo que hace falta para armar el mapa
    /// desde el estado igual que el original, que usa `.collect()`: ante una
    /// raiz repetida gana la ultima aparicion.
    pub fn poner(&mut self, k: H256, v: Vec<bool>) {
        match self.posicion(&k) {
            Some(p) => match self.valores.get_mut(p) {
                Some(x) => *x = v,
                None => {}
            },
            None => {
                self.claves.push(k);
                self.valores.push(v);
            }
        }
    }

    /// Marca que el validador `j` voto, en la entrada `p`.
    pub fn votar(&mut self, p: usize, j: usize) {
        match self.valores.get_mut(p) {
            Some(votos) => match votos.get_mut(j) {
                Some(b) => *b = true,
                None => {}
            },
            None => {}
        }
    }

    /// Cuantos votos tiene la entrada `p`.
    pub fn largo_votos(&self, p: usize) -> usize {
        match self.valores.get(p) {
            Some(votos) => votos.len(),
            None => 0,
        }
    }

    /// Si el validador `i` voto en la entrada `p`.
    ///
    /// Accede a traves de la coleccion cada vez, en vez de sacar una
    /// referencia y sostenerla: un borrow hacia adentro de una coleccion
    /// retenido a lo largo de un loop hace fallar a Aeneas.
    pub fn voto(&self, p: usize, i: usize) -> bool {
        match self.valores.get(p) {
            Some(votos) => match votos.get(i) {
                Some(true) => true,
                _ => false,
            },
            None => false,
        }
    }

    /// Cuantos votaron en la entrada `p`.
    pub fn cuenta_votos(&self, p: usize) -> usize {
        let mut n = 0;
        let largo = self.largo_votos(p);
        for i in 0..largo {
            if self.voto(p, i) {
                n += 1;
            }
        }
        n
    }

    /// Saca del mapa los votos de la entrada `i` y los devuelve. En su lugar
    /// queda una lista vacia.
    ///
    /// Es `votos` sin la copia: mueve la lista en vez de clonarla. Sirve
    /// cuando la entrada no se va a volver a leer.
    ///
    /// `mem::replace` y no `mem::take`: el primero tiene modelo en la
    /// biblioteca de hax, y el segundo lo tendriamos que suponer nosotros.
    pub fn tomar_votos(&mut self, i: usize) -> Vec<bool> {
        match self.valores.get_mut(i) {
            Some(v) => core::mem::replace(v, Vec::new()),
            None => Vec::new(),
        }
    }

    /// Saca del mapa la clave `k`.
    ///
    /// Arma el mapa de nuevo sin esa clave, moviendo los votos de las demas
    /// en vez de copiarlos. No usa `Vec::remove`: asi el resultado es el
    /// mismo que el de filtrar, haya o no claves repetidas.
    pub fn sin(&mut self, k: &H256) {
        let mut m = MapaVotos::nuevo();
        for i in 0..self.claves.len() {
            let c = self.clave(i);
            if c != *k {
                m.claves.push(c);
                m.valores.push(self.tomar_votos(i));
            }
        }
        *self = m;
    }

    /// Deja en el mapa solo las posiciones marcadas en `conservar`.
    ///
    /// Reemplaza al `retain` con closure del original: el que llama decide
    /// afuera, con un loop, cuales se quedan. Mueve los votos, no los copia.
    pub fn filtrado(&mut self, conservar: &[bool]) {
        let mut m = MapaVotos::nuevo();
        for i in 0..self.claves.len() {
            if bandera(conservar, i) {
                m.claves.push(self.clave(i));
                m.valores.push(self.tomar_votos(i));
            }
        }
        *self = m;
    }

    /// Las claves ordenadas, para que todos los nodos produzcan la misma
    /// representacion del estado.
    ///
    /// Ordenamiento por insercion escrito a mano: `Vec::sort` usa comparadores
    /// y no esta en los modelos de Aeneas.
    pub fn claves_ordenadas(&self) -> Vec<H256> {
        let mut salida: Vec<H256> = Vec::new();
        for i in 0..self.claves.len() {
            salida.push(self.clave(i));
        }
        // Insercion. El loop interno vive en `burbujear` para no anidar, y
        // todo va por copia para no ligar referencias.
        for i in 1..salida.len() {
            burbujear(&mut salida, i);
        }
        salida
    }
}

impl Default for MapaVotos {
    fn default() -> Self {
        Self::nuevo()
    }
}

/// Lee una bandera de un `&[bool]` por copia.
fn bandera(v: &[bool], i: usize) -> bool {
    match v.get(i) {
        Some(true) => true,
        _ => false,
    }
}

/// Lee una raiz de un `Vec<H256>` por copia.
fn raiz_de(v: &Vec<H256>, i: usize) -> H256 {
    match v.get(i) {
        Some(x) => *x,
        None => H256::ZERO,
    }
}

/// Baja el elemento `i` hasta su lugar. Es el loop interno del ordenamiento
/// por insercion, en funcion aparte porque un loop adentro de otro no traduce.
fn burbujear(v: &mut Vec<H256>, i: usize) {
    let mut j = i;
    let mut seguir = true;
    while seguir && j > 0 {
        let a = raiz_de(v, j - 1);
        let b = raiz_de(v, j);
        if b < a {
            match v.get_mut(j - 1) {
                Some(p) => *p = b,
                None => {}
            }
            match v.get_mut(j) {
                Some(p) => *p = a,
                None => {}
            }
            j -= 1;
        } else {
            seguir = false;
        }
    }
}
