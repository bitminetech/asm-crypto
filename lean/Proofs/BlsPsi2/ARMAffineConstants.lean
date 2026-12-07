import Proofs.BlsPsi2.ARMAffine

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def affineFpInverse (base : Address) : Address :=
  BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base))

def affineExponent (base : Address) : Region := BlsFpInverse.ARM64.exponentArea (affineFpInverse base)
def affineOne (base : Address) : Region := BlsFpInverse.ARM64.oneArea (affineFpInverse base)
def affineModulus (base : Address) : Region := BlsFpInverse.ARM64.modulusArea (affineFpInverse base)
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

theorem affine_constants {base : Address} (c : Invocation base) {m : Arm64.Memory}
    (kept : keepsAffineConstants base c.cpu.mem m) : AffineConstants c m := by
  refine ⟨read_field_agree _ c.affineExponentValid (fun p h => kept p (.inl (.inl h))),
    read_field_agree _ c.affineOneValid (fun p h => kept p (.inl (.inr (.inl h)))),
    read_field_agree _ (modulus_value_valid c) (fun p h => kept p (.inl (.inr (.inr (modulus_byte h))))),
    ?_,?_⟩
  · apply read64_eq_of_cells
    intro i
    apply kept _ ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.affineModulusValid _ (by
      change 48 + i.val < 56; have := i.isLt; omega)
  · apply packed_read
    intro j hj
    apply read64_eq_of_cells
    intro i
    apply kept _ ∘ Or.inr
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.affineSquareValid _ (by
      change 8 * j + i.val < 96; have := i.isLt; omega)

end Crypto.BlsPsi2.ARM64
