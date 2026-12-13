import Proofs.BlsPsi2.ARMAffine

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def affineFpInverse (base : Address) : Address :=
  BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base))

def affineExponent (base : Address) : Region := BlsFpInverse.ARM64.Standard.exponentArea (affineFpInverse base)
def affineOne (base : Address) : Region := BlsFpInverse.ARM64.Standard.oneArea (affineFpInverse base)
def affineModulus (base : Address) : Region := BlsFpInverse.ARM64.Standard.modulusArea (affineFpInverse base)
def affineSquares (base : Address) : Region := BlsG2Affine.ARM64.mulConstants (affineAt base)

def keepsAffineConstants (base : Address) (before after : Arm64.Memory) : Prop :=
  ∀ p, BlsG2Affine.ARM64.constantMember (affineAt base) p → after.cells p = before.cells p

private theorem modulus_value_valid {base : Address} (c : Invocation base) :
    (BlsFp2Mul.fieldRegion (affineModulus base).base).Valid := by
  have h := c.affineModulusValid
  change (affineModulus base).base.toNat + 56 ≤ 2^64 at h
  change (affineModulus base).base.toNat + 48 ≤ 2^64
  omega

private theorem modulus_byte {base p : Address} (h : (BlsFp2Mul.fieldRegion (affineModulus base).base).Contains p) :
    (affineModulus base).Contains p := by
  change (affineModulus base).base.toNat ≤ p.toNat ∧
    p.toNat < (affineModulus base).base.toNat+48 at h
  change (affineModulus base).base.toNat ≤ p.toNat ∧
    p.toNat < (affineModulus base).base.toNat+56
  exact ⟨h.1,by have := h.2; omega⟩

private theorem packed_read {m n : Arm64.Memory} (p : Address) (size : Nat)
    (agree : ∀ i < size, m.read64 (p+BitVec.ofNat 64 (8 * i)) = n.read64 (p+BitVec.ofNat 64 (8 * i))) :
    BlsFp2Mul.ARM64.readWords m p size = BlsFp2Mul.ARM64.readWords n p size := by
  unfold BlsFp2Mul.ARM64.readWords
  apply List.map_congr_left
  intro i hi
  exact agree i (List.mem_range.mp hi)

structure AffineConstants {base : Address} (c : Invocation base) (m : Arm64.Memory) : Prop where
  exp : readWords m (affineExponent base).base = readWords c.cpu.mem (affineExponent base).base
  one : readWords m (affineOne base).base = readWords c.cpu.mem (affineOne base).base
  modulus : readWords m (affineModulus base).base = readWords c.cpu.mem (affineModulus base).base
  inverse : m.read64 ((affineModulus base).base+48#64) = c.cpu.mem.read64 ((affineModulus base).base+48#64)
  squares : BlsFp2Mul.ARM64.readWords m (affineSquares base).base 12 =
    BlsFp2Mul.ARM64.readWords c.cpu.mem (affineSquares base).base 12
  affMul : readWords m (BlsG2Affine.ARM64.mulPool (affineAt base)).base = modulusWords
  affMulInv : m.read64 ((BlsG2Affine.ARM64.mulPool (affineAt base)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affAdd : readWords m (BlsFp2Inverse.ARM64.addConstants (BlsG2Affine.ARM64.inverseBase (affineAt base))).base = modulusWords
  affNeg : readWords m (BlsFp2Inverse.ARM64.negateConstants (BlsG2Affine.ARM64.inverseBase (affineAt base))).base = modulusWords
  affSquare : ∀ op, readWords m (BlsFp2SquareStandard.ARM64.constants (BlsG2Affine.ARM64.squareBase (affineAt base)) op).base = modulusWords

set_option maxRecDepth 18000 in
theorem affine_constants {base : Address} (c : Invocation base) {m : Arm64.Memory}
    (kept : keepsAffineConstants base c.cpu.mem m) : AffineConstants c m := by
  have pool (r : Region) (extent : 48 ≤ r.bytes) (valid : r.Valid)
      (member : ∀ p, r.Contains p → BlsG2Affine.ARM64.constantMember (affineAt base) p) :
      readWords m r.base = readWords c.cpu.mem r.base := by
    apply read_field_agree
    · change r.base.toNat + 48 ≤ 2^64
      change r.base.toNat + r.bytes ≤ 2^64 at valid
      omega
    · intro p h
      exact kept p (member p ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left extent _)⟩)
  refine ⟨read_field_agree _ c.affineExponentValid (fun p h => kept p (.inl (.inl (.inl h)))),
    read_field_agree _ c.affineOneValid (fun p h => kept p (.inl (.inl (.inr (.inl h))))),
    read_field_agree _ (modulus_value_valid c) (fun p h => kept p (.inl (.inl (.inr (.inr (modulus_byte h)))))),
    ?_,?_,
    (pool _ (by change 48 ≤ 56; decide) c.affineMulPoolValid (fun _ h => .inr (.inr (.inl h)))).trans c.affineMulPoolValue,
    ?_,
    (pool _ (by change 48 ≤ 48; decide) c.affineInverseAddValid (fun _ h => .inl (.inr (.inl h)))).trans c.affineInverseAddValue,
    (pool _ (by change 48 ≤ 48; decide) c.affineInverseNegateValid (fun _ h => .inl (.inr (.inr h)))).trans c.affineInverseNegateValue,
    fun op => (pool _ (by cases op <;> first | (change 48 ≤ 48; decide) | (change 48 ≤ 56; decide)) (c.affineSquarePoolValid op)
      (fun _ h => .inr (.inr (.inr ⟨op,h⟩)))).trans (c.affineSquarePoolValue op)⟩
  · apply read64_eq_of_cells
    intro i
    apply kept _ ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.affineModulusValid _ (by
      change 48 + i.val < 56; have := i.isLt; omega)
  · apply packed_read
    intro j hj
    apply read64_eq_of_cells
    intro i
    apply kept _ ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.affineSquareValid _ (by
      change 8 * j + i.val < 96; have := i.isLt; omega)
  · rw [← c.affineMulPoolInverse]
    apply read64_eq_of_cells
    intro i
    apply kept _ ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.affineMulPoolValid _ (by
      change 48 + i.val < 56
      have := i.isLt
      omega)

end Crypto.BlsPsi2.ARM64
