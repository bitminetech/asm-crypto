import Proofs.BlsFp12Conjugate.Halves

namespace Crypto.BlsFp12Conjugate

open Crypto.Baseline (Region)

def slice (whole : Region) (offset width : Nat) : Region :=
  ⟨whole.base + BitVec.ofNat 64 offset, width⟩

private theorem slice_start (whole : Region) (offset : Nat) (valid : whole.Valid) (within : offset < whole.bytes) :
    (slice whole offset 0).base.toNat = whole.base.toNat + offset := by
  have bound : whole.base.toNat + whole.bytes ≤ 2 ^ 64 := valid
  simp only [slice, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : whole.base.toNat + offset < 2 ^ 64)]

theorem slice_valid (whole : Region) (offset width : Nat) (valid : whole.Valid)
    (within : offset + width ≤ whole.bytes) (positive : 0 < width) : (slice whole offset width).Valid := by
  have bound : whole.base.toNat + whole.bytes ≤ 2 ^ 64 := valid
  change (slice whole offset 0).base.toNat + width ≤ 2 ^ 64
  rw [slice_start whole offset valid (by omega)]
  omega

theorem slice_inside (whole : Region) (offset width : Nat) (valid : whole.Valid)
    (within : offset + width ≤ whole.bytes) (positive : 0 < width)
    (p : Word) (here : (slice whole offset width).Contains p) : whole.Contains p := by
  change (slice whole offset 0).base.toNat ≤ p.toNat ∧
    p.toNat < (slice whole offset 0).base.toNat + width at here
  rw [slice_start whole offset valid (by omega)] at here
  change whole.base.toNat ≤ p.toNat ∧ p.toNat < whole.base.toNat + whole.bytes
  omega

theorem slices_disjoint (whole : Region) (aoff alen boff blen : Nat) (valid : whole.Valid)
    (before : aoff + alen ≤ boff) (fits : boff + blen ≤ whole.bytes)
    (positiveA : 0 < alen) (positiveB : 0 < blen) :
    (slice whole aoff alen).Disjoint (slice whole boff blen) := by
  intro p both
  obtain ⟨a, b⟩ := both
  change (slice whole aoff 0).base.toNat ≤ p.toNat ∧ p.toNat < (slice whole aoff 0).base.toNat + alen at a
  change (slice whole boff 0).base.toNat ≤ p.toNat ∧ p.toNat < (slice whole boff 0).base.toNat + blen at b
  rw [slice_start whole aoff valid (by omega)] at a
  rw [slice_start whole boff valid (by omega)] at b
  omega

end Crypto.BlsFp12Conjugate
