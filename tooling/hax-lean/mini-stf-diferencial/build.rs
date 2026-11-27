// Prende `hash_real`: saca del medio las cinco implementaciones del hash
// sustituto de ../mini-stf/src/tipos.rs. Las reemplaza src/puente.rs.
fn main() {
    println!("cargo::rustc-check-cfg=cfg(hash_real)");
    println!("cargo::rustc-cfg=hash_real");
}
