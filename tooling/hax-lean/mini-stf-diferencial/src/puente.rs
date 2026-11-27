//! Conversion entre los tipos de mini-stf y los de ethlambda, y el hash real.
//!
//! Los tipos de mini-stf son copia campo por campo de los de ethlambda, asi
//! que cada conversion es copiar los campos. `_s` va hacia el tipo de ellos
//! ("suyo") y `_n` hacia el de mini-stf ("nuestro").
//!
//! Al final estan las cinco implementaciones de `HashTreeRoot` que reemplazan
//! al hash sustituto: convierten el valor y le piden la raiz a ethlambda.
use crate::tipos as n;
use ethlambda_types::{
    attestation as ea, block as eb, checkpoint as ec, primitives as ep, state as es,
};

macro_rules! bits_a_suyo {
    ($b:expr, $t:ty) => {{
        let b = $b;
        let mut r = <$t>::with_length(b.len()).unwrap();
        for i in 0..b.len() {
            if b.get(i) == Some(true) {
                r.set(i, true).unwrap();
            }
        }
        r
    }};
}
macro_rules! bits_a_nuestro {
    ($b:expr, $t:ty) => {{
        let b = $b;
        let mut r = <$t>::with_length(b.len()).unwrap();
        for i in 0..b.len() {
            if b.get(i) == Some(true) {
                r.set(i, true).unwrap();
            }
        }
        r
    }};
}

pub fn raiz_s(x: &n::H256) -> ep::H256 { ep::H256(x.0) }
pub fn raiz_n(x: &ep::H256) -> n::H256 { n::H256(x.0) }

pub fn cp_s(c: &n::Checkpoint) -> ec::Checkpoint { ec::Checkpoint { root: raiz_s(&c.root), slot: c.slot } }
pub fn cp_n(c: &ec::Checkpoint) -> n::Checkpoint { n::Checkpoint { root: raiz_n(&c.root), slot: c.slot } }

pub fn datos_s(d: &n::AttestationData) -> ea::AttestationData {
    ea::AttestationData { slot: d.slot, head: cp_s(&d.head), target: cp_s(&d.target), source: cp_s(&d.source) }
}
pub fn datos_n(d: &ea::AttestationData) -> n::AttestationData {
    n::AttestationData { slot: d.slot, head: cp_n(&d.head), target: cp_n(&d.target), source: cp_n(&d.source) }
}

pub fn header_s(h: &n::BlockHeader) -> eb::BlockHeader {
    eb::BlockHeader { slot: h.slot, proposer_index: h.proposer_index, parent_root: raiz_s(&h.parent_root), state_root: raiz_s(&h.state_root), body_root: raiz_s(&h.body_root) }
}
pub fn header_n(h: &eb::BlockHeader) -> n::BlockHeader {
    n::BlockHeader { slot: h.slot, proposer_index: h.proposer_index, parent_root: raiz_n(&h.parent_root), state_root: raiz_n(&h.state_root), body_root: raiz_n(&h.body_root) }
}

pub fn body_s(b: &n::BlockBody) -> eb::BlockBody {
    let v: Vec<ea::AggregatedAttestation> = b.attestations.iter().map(|a| ea::AggregatedAttestation {
        aggregation_bits: bits_a_suyo!(&a.aggregation_bits, ea::AggregationBits),
        data: datos_s(&a.data),
    }).collect();
    eb::BlockBody { attestations: v.try_into().unwrap() }
}
pub fn body_n(b: &eb::BlockBody) -> n::BlockBody {
    let v: Vec<n::AggregatedAttestation> = b.attestations.iter().map(|a| n::AggregatedAttestation {
        aggregation_bits: bits_a_nuestro!(&a.aggregation_bits, n::AggregationBits),
        data: datos_n(&a.data),
    }).collect();
    n::BlockBody { attestations: v.try_into().unwrap() }
}

pub fn bloque_s(b: &n::Block) -> eb::Block {
    eb::Block { slot: b.slot, proposer_index: b.proposer_index, parent_root: raiz_s(&b.parent_root), state_root: raiz_s(&b.state_root), body: body_s(&b.body) }
}
pub fn bloque_n(b: &eb::Block) -> n::Block {
    n::Block { slot: b.slot, proposer_index: b.proposer_index, parent_root: raiz_n(&b.parent_root), state_root: raiz_n(&b.state_root), body: body_n(&b.body) }
}

pub fn estado_s(s: &n::State) -> es::State {
    let hist: Vec<ep::H256> = s.historical_block_hashes.iter().map(raiz_s).collect();
    let vals: Vec<es::Validator> = s.validators.iter().map(|v| es::Validator {
        attestation_pubkey: v.attestation_pubkey, proposal_pubkey: v.proposal_pubkey, index: v.index,
    }).collect();
    let jr: Vec<ep::H256> = s.justifications_roots.iter().map(raiz_s).collect();
    es::State {
        config: es::StateConfig { genesis_time: s.config.genesis_time },
        slot: s.slot,
        latest_block_header: header_s(&s.latest_block_header),
        latest_justified: cp_s(&s.latest_justified),
        latest_finalized: cp_s(&s.latest_finalized),
        historical_block_hashes: hist.try_into().unwrap(),
        justified_slots: bits_a_suyo!(&s.justified_slots, es::JustifiedSlots),
        validators: vals.try_into().unwrap(),
        justifications_roots: jr.try_into().unwrap(),
        justifications_validators: bits_a_suyo!(&s.justifications_validators, es::JustificationValidators),
    }
}
pub fn estado_n(s: &es::State) -> n::State {
    let hist: Vec<n::H256> = s.historical_block_hashes.iter().map(raiz_n).collect();
    let vals: Vec<n::Validator> = s.validators.iter().map(|v| n::Validator {
        attestation_pubkey: v.attestation_pubkey, proposal_pubkey: v.proposal_pubkey, index: v.index,
    }).collect();
    let jr: Vec<n::H256> = s.justifications_roots.iter().map(raiz_n).collect();
    n::State {
        config: n::StateConfig { genesis_time: s.config.genesis_time },
        slot: s.slot,
        latest_block_header: header_n(&s.latest_block_header),
        latest_justified: cp_n(&s.latest_justified),
        latest_finalized: cp_n(&s.latest_finalized),
        historical_block_hashes: hist.try_into().unwrap(),
        justified_slots: bits_a_nuestro!(&s.justified_slots, n::JustifiedSlots),
        validators: vals.try_into().unwrap(),
        justifications_roots: jr.try_into().unwrap(),
        justifications_validators: bits_a_nuestro!(&s.justifications_validators, n::JustificationValidators),
    }
}

// El hash real, en lugar del sustituto polinomico: convertir y pedirselo a
// ethlambda.
use ep::HashTreeRoot as _;
impl n::HashTreeRoot for n::AttestationData {
    fn hash_tree_root(&self) -> n::H256 { raiz_n(&datos_s(self).hash_tree_root()) }
}
impl n::HashTreeRoot for n::BlockHeader {
    fn hash_tree_root(&self) -> n::H256 { raiz_n(&header_s(self).hash_tree_root()) }
}
impl n::HashTreeRoot for n::BlockBody {
    fn hash_tree_root(&self) -> n::H256 { raiz_n(&body_s(self).hash_tree_root()) }
}
impl n::HashTreeRoot for n::Block {
    fn hash_tree_root(&self) -> n::H256 { raiz_n(&bloque_s(self).hash_tree_root()) }
}
impl n::HashTreeRoot for n::State {
    fn hash_tree_root(&self) -> n::H256 { raiz_n(&estado_s(self).hash_tree_root()) }
}

// Listas de bits como `Vec<bool>`, para armar y romper estados en los tests.
pub fn bits_de_ventana(b: &es::JustifiedSlots) -> Vec<bool> {
    (0..b.len()).map(|i| b.get(i) == Some(true)).collect()
}
pub fn ventana_de(v: &[bool]) -> es::JustifiedSlots {
    let mut r = es::JustifiedSlots::with_length(v.len()).unwrap();
    for (i, &x) in v.iter().enumerate() {
        if x {
            r.set(i, true).unwrap();
        }
    }
    r
}
pub fn bits_de_votos(b: &es::JustificationValidators) -> Vec<bool> {
    (0..b.len()).map(|i| b.get(i) == Some(true)).collect()
}
pub fn votos_de(v: &[bool]) -> es::JustificationValidators {
    let mut r = es::JustificationValidators::with_length(v.len()).unwrap();
    for (i, &x) in v.iter().enumerate() {
        if x {
            r.set(i, true).unwrap();
        }
    }
    r
}
pub fn ventana_n(b: &es::JustifiedSlots) -> n::JustifiedSlots {
    bits_a_nuestro!(b, n::JustifiedSlots)
}
pub fn ventana_s(b: &n::JustifiedSlots) -> es::JustifiedSlots {
    bits_a_suyo!(b, es::JustifiedSlots)
}
