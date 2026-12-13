import Proofs.BlsPsi.ARMMulAdmission
import Proofs.BlsPsi.ARMCoordinateValue
import Proofs.BlsPsi.ARMThroughAffine

namespace Crypto.BlsPsi.ARM64

set_option maxRecDepth 16000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp6Mul (reduced fromFp2)
open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.BlsPsi2 (Coordinate readCoordinate coefficientNeg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrMul (pack)

def constantValue (y : Bool) : Coordinate := if y then yMultiplier else xMultiplier

theorem constant_reduced (y : Bool) : reduced (constantValue y) := by
  unfold reduced
  cases y <;> decide +kernel

theorem conjugate_reduced (p : Coordinate) (valid : reduced p) : reduced (conjugate p) := by
  refine ⟨valid.1,?_⟩
  change coefficientNeg p.2 < modulus
  unfold coefficientNeg
  have positive := BlsFpNeg.modulus_positive
  split <;> omega

theorem affine_reduced (p : BlsG2Neg.Point) (y : Bool) :
    reduced (if y then (BlsG2Affine.reference p).2 else (BlsG2Affine.reference p).1) := by
  cases y
  · exact ⟨((BlsG2Affine.decode p).toAffine.1.c0).lt,((BlsG2Affine.decode p).toAffine.1.c1).lt⟩
  · exact ⟨((BlsG2Affine.decode p).toAffine.2.c0).lt,((BlsG2Affine.decode p).toAffine.2.c1).lt⟩

private theorem initial_multiplier {base : Address} (c : Invocation base) (y : Bool) :
    readCoordinate c.cpu.mem (mulConstant base y).base = constantValue y := by
  cases y
  · rw [mul_constant_shape]
    rw [show coordinateOffset false = 0#64 from rfl,BitVec.add_zero]
    exact c.xMultiplierValue
  · rw [mul_constant_shape]
    exact c.yMultiplierValue

theorem coordinate_constant {base : Address} (c : Invocation base) (y : Bool) {m : Arm64.Memory}
    (preserved : ∀ p, constantMember base p → m.cells p = c.cpu.mem.cells p) :
    readCoordinate m (mulConstant base y).base = constantValue y := by
  have bytes := Crypto.BlsFp6Neg.fp2_bytes_agree m c.cpu.mem (mul_const_valid c y)
    (fun p h => preserved p (.inl (mul_const_inside c y h)))
  exact (congrArg Crypto.BlsFp2Add.Coefficients.values bytes).trans (initial_multiplier c y)

theorem known_mul_values {base : Address} (c : Invocation base) {y : Bool} {s : State}
    (preserved : ∀ p, constantMember base p → s.mem.cells p = c.cpu.mem.cells p)
    (conjugated : reduced (readCoordinate s.mem (s.sp+192#64))) : MulValues base y s := by
  let pool := BlsFp2MulStandard.ARM64.constants (multiplyAt base)
  have poolValid : (fieldRegion pool.base).Valid := by
    have valid : pool.base.toNat+56 ≤ 2^64 := c.mulPoolValid
    change pool.base.toNat+48 ≤ 2^64
    omega
  have poolBytes : ∀ p, (fieldRegion pool.base).Contains p → pool.Contains p := by
    intro p h
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat+48 at h
    exact ⟨h.1,by change p.toNat < pool.base.toNat+56; have := h.2; omega⟩
  have words := read_field_agree pool.base poolValid (fun p h => preserved p (.inr (.inr (.inr (.inl (poolBytes p h))))))
  refine ⟨?_,conjugated,?_,?_,?_⟩
  · rw [coordinate_constant c y preserved]
    exact constant_reduced y
  · change pack (BlsFp2Mul.ARM64.readWords s.mem pool.base 6) = _
    rw [packed_words,words,c.mulModulus]
    exact BlsFpNeg.modulusWords_value
  · change s.mem.read64 (pool.base+48#64) = _
    rw [← c.mulInverse]
    apply read64_eq_of_cells
    intro j
    apply preserved _ ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.mulPoolValid _ (by
      change (48+Fin.val j) < 56; have := j.isLt; omega)
  · have same := BlsFp2Mul.ARM64.readWords_of_cells _ _ c.mulSquareValid
      (fun p h => preserved p (.inr (.inr (.inr (.inr (.inl h))))))
    exact (congrArg pack same).trans c.mulSquare

theorem neg_pool_match {base : Address} (c : Invocation base) {m : Arm64.Memory}
    (preserved : ∀ p, constantMember base p → m.cells p = c.cpu.mem.cells p) :
    readWords m (BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base = BlsFpNeg.modulusWords :=
  (read_field_agree _ c.negPoolValid (fun p h => preserved p (.inr (.inr (.inr (.inr (.inr h))))))).trans c.negPool

end Crypto.BlsPsi.ARM64
