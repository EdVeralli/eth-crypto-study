//! Numeros al azar con semilla, sin dependencias: splitmix64.
//!
//! La semilla fija hace que cada corrida genere exactamente los mismos casos.
//! Un caso que falla se vuelve a generar con su semilla.

pub struct Azar(u64);

impl Azar {
    pub fn nuevo(semilla: u64) -> Self {
        Azar(semilla.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03)
    }

    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Un numero en `0..n`. Con `n == 0` devuelve 0.
    pub fn hasta(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.u64() % n
        }
    }

    pub fn indice(&mut self, n: usize) -> usize {
        self.hasta(n as u64) as usize
    }

    /// Verdadero una de cada `n` veces.
    pub fn uno_en(&mut self, n: u64) -> bool {
        self.hasta(n) == 0
    }
}
