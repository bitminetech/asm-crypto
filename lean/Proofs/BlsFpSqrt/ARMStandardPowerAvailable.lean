import Proofs.BlsFpSqrt.ARMStandardPowerGeometry

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)

theorem saved_inside {base : Address} (c : Invocation base) {p : Address}
    (hit : (savedArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  (stack_subset c 1040 96 (by decide)).2 _ hit

theorem candidate_inside {base : Address} (c : Invocation base) {p : Address}
    (hit : (candidateArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  (stack_subset c 944 48 (by decide)).2 _ hit

theorem child_inside {base : Address} (c : Invocation base) {p : Address}
    (hit : (childFrame c.cpu).Contains p) : (frame c.cpu).Contains p :=
  (stack_subset c 0 944 (by decide)).2 _ hit

theorem saved_input {base : Address} (c : Invocation base) :
    readWords (poweredEntry c.cpu).mem (inputArea c.cpu).base =
      readWords c.cpu.mem (inputArea c.cpu).base := by
  apply read_field_agree _ c.inputValid
  exact fun p hit => frame_outside c p (fun saved => c.stackInput p ⟨saved_inside c saved, hit⟩)

theorem saved_exponent {base : Address} (c : Invocation base) :
    readWords (poweredEntry c.cpu).mem (exponentArea base).base =
      readWords c.cpu.mem (exponentArea base).base := by
  apply read_field_agree _ c.exponentValid
  exact fun p hit => frame_outside c p
    (fun saved => c.constantsDisjoint p (.inr (saved_inside c saved)) (.inl hit))

theorem saved_one {base : Address} (c : Invocation base) :
    readWords (poweredEntry c.cpu).mem (oneArea base).base =
      readWords c.cpu.mem (oneArea base).base := by
  apply read_field_agree _ c.oneValid
  exact fun p hit => frame_outside c p
    (fun saved => c.constantsDisjoint p (.inr (saved_inside c saved)) (.inr (.inl hit)))

theorem saved_modulus {base : Address} (c : Invocation base) :
    readWords (poweredEntry c.cpu).mem (modulusArea base).base =
      readWords c.cpu.mem (modulusArea base).base := by
  have valid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have large := c.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2 ^ 64 at large
    change (modulusArea base).base.toNat + 48 ≤ 2 ^ 64
    omega
  apply read_field_agree _ valid
  intro p hit
  apply frame_outside
  intro saved
  apply c.constantsDisjoint p (.inr (saved_inside c saved))
  right; right
  change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 56
  change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 48 at hit
  exact ⟨hit.1, by have := hit.2; omega⟩

theorem saved_inverse {base : Address} (c : Invocation base) :
    (poweredEntry c.cpu).mem.read64 ((modulusArea base).base + 48#64) =
      c.cpu.mem.read64 ((modulusArea base).base + 48#64) := by
  apply read64_eq_of_cells
  intro i
  apply frame_outside
  intro saved
  apply c.constantsDisjoint _ (.inr (saved_inside c saved))
  right; right
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.modulusValid
  have hi := i.isLt
  change 48 + i.val < 56
  omega

theorem child_stack_available {base : Address} (c : Invocation base) : 944 ≤ (candidateAt c.cpu).toNat := by
  have available : 1136 ≤ c.cpu.sp.toNat := c.stackAvailable
  have nowrap := frame_base_end c.cpu.sp 192 (by omega : 192 ≤ c.cpu.sp.toNat)
  change (candidateAt c.cpu).toNat + 192 = c.cpu.sp.toNat at nowrap
  omega

theorem aligned_candidate {base : Address} (c : Invocation base) :
    (candidateAt c.cpu).toNat % 16 = 0 := by
  have available : 1136 ≤ c.cpu.sp.toNat := c.stackAvailable
  have nowrap := frame_base_end c.cpu.sp 192 (by omega : 192 ≤ c.cpu.sp.toNat)
  change (candidateAt c.cpu).toNat + 192 = c.cpu.sp.toNat at nowrap
  have mask := congrArg BitVec.toNat (eq_of_beq c.alignedSP)
  change c.cpu.sp.toNat &&& (2 ^ 4 - 1) = 0 at mask
  rw [Nat.and_two_pow_sub_one_eq_mod] at mask
  omega

theorem candidate_no_input {base : Address} (c : Invocation base) :
    (candidateArea c.cpu).Disjoint (inputArea c.cpu) :=
  fun p hit => c.stackInput p ⟨candidate_inside c hit.1, hit.2⟩

theorem child_no_input {base : Address} (c : Invocation base) :
    (childFrame c.cpu).Disjoint (inputArea c.cpu) :=
  fun p hit => c.stackInput p ⟨child_inside c hit.1, hit.2⟩

theorem child_no_candidate {base : Address} (c : Invocation base) :
    (childFrame c.cpu).Disjoint (candidateArea c.cpu) :=
  regionSlices_disjoint _ 0 944 944 48 c.stackValid (by decide) (by change 944 + 48 ≤ stackBytes; decide)

end Crypto.BlsFpSqrt.ARM64.Standard
