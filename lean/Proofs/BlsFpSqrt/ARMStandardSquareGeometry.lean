import Proofs.BlsFpSqrt.ARMStandardSquareEntry
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput frameAddress)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
theorem after_power_const {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (p : Address) (constant : constantsMember base p) : s.mem.cells p = c.cpu.mem.cells p := by
  have out : ¬(frame c.cpu).Contains p := fun stack => c.constantsDisjoint p (.inr stack) constant
  exact (pow.frame p (fun hit => out (child_inside c hit)) (fun hit => out (candidate_inside c hit))).trans
    (frame_outside c p (fun hit => out (saved_inside c hit)))

theorem square_modulus {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    tableInput (squareEntry s).mem ((modulusArea base).base) = Crypto.BlsFpNeg.modulusWords := by
  rw [(square_entry s pow.pc).memory, ← c.modulusValue]
  apply Crypto.BlsFp2Mul.read_field_agree
  · have large := c.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2 ^ 64 at large
    change (modulusArea base).base.toNat + 48 ≤ 2 ^ 64
    omega
  · intro p hit
    apply after_power_const c pow
    right; right
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 48 at hit
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 56
    exact ⟨hit.1, by have := hit.2; omega⟩

theorem square_inverse {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    (squareEntry s).mem.read64 ((modulusArea base).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  rw [(square_entry s pow.pc).memory, ← c.inverseValue]
  apply read64_eq_of_cells
  intro i
  apply after_power_const c pow
  right; right
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.modulusValid
  have hi := i.isLt
  change 48 + i.val < 56
  omega

theorem stack_alignment {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    frameAddress (squareEntry s) &&& 15#64 = 0#64 := by
  rw [square_frame c pow, square_spill_base]
  have candidate := aligned_candidate c
  apply Crypto.BlsFpToBytes.ARM64.stack_aligned_sub
  · apply BitVec.eq_of_toNat_eq
    change (candidateAt c.cpu).toNat &&& (2 ^ 4 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  · decide

end Crypto.BlsFpSqrt.ARM64.Standard
