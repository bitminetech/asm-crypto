import Proofs.BlsFpSqrt.ARMStandardPowerCode
import Proofs.BlsFpPow.ARMStandardSerial
import Proofs.BlsFpSqrt.ARMStandardView
namespace Crypto.BlsFpSqrt.ARM64.Standard
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpPow.ARM64.Standard (wrapperArea productArea)
open Classical

theorem projected_input_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 :=
  (congrArg (fun r : Region => r.base.toNat % 8) ((narrow_input base c.cpu).trans (child_input c))).trans
    c.inputAligned

theorem candidate_word_aligned {base : Address} (c : Invocation base) :
    (candidateAt c.cpu).toNat % 8 = 0 := by
  have sixteen := aligned_candidate c
  omega

theorem projected_output_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 := by
  have region := (narrow_output base c.cpu).trans (child_output c)
  exact ((congrArg (fun r : Region => r.base.toNat % 8) region).trans
    (congrArg (fun p : Address => p.toNat % 8) (candidate_base c.cpu))).trans (candidate_word_aligned c)

theorem projected_exponent_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 :=
  (congrArg (fun r : Region => r.base.toNat % 8) ((narrow_exponent base c.cpu).trans (child_exponent c))).trans
    c.exponentAligned

theorem transport_disjoint {a b x y : Region} (left : a = x) (right : b = y)
    (outside : x.Disjoint y) : a.Disjoint b := by
  cases left
  cases right
  exact outside

theorem projected_input_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu) = inputArea c.cpu :=
  (narrow_input base c.cpu).trans (child_input c)

theorem projected_candidate_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base c.cpu) = candidateArea c.cpu :=
  (narrow_output base c.cpu).trans (child_output c)

theorem projected_exponent_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base c.cpu) = exponentArea base :=
  (narrow_exponent base c.cpu).trans (child_exponent c)

theorem projected_stack_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.fullStack (narrowedPower base c.cpu) = childFrame c.cpu :=
  (narrow_stack base c.cpu).trans (child_frame c)

theorem candidate_no_exponent {base : Address} (c : Invocation base) :
    (candidateArea c.cpu).Disjoint (exponentArea base) :=
  fun p hit => c.constantsDisjoint p (.inr (candidate_inside c hit.1)) (.inl hit.2)

theorem child_no_exponent {base : Address} (c : Invocation base) :
    (childFrame c.cpu).Disjoint (exponentArea base) :=
  fun p hit => c.constantsDisjoint p (.inr (child_inside c hit.1)) (.inl hit.2)

theorem projected_exclusive {base : Address} (c : Invocation base) (p : Address)
    (held : (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (narrowedPower base c.cpu)).exclusive p) :
    (powerScope base c.cpu).exclusive p :=
  held.elim (fun h => .inl (narrow_output base c.cpu ▸ h)) (fun h => .inr (narrow_stack base c.cpu ▸ h))

theorem narrow_read {base : Address} (c : Invocation base) (p : Address)
    (held : (powerScope base c.cpu).protected p) (grant : (poweredEntry c.cpu).mem.canRead p 1 = true) :
    (narrowedPower base c.cpu).mem.canRead p 1 = true :=
  ((congrArg (fun m : Arm64.Memory => m.canRead p 1) (narrow_mem base c.cpu)).trans
    (mask_read (powerScope base c.cpu) (poweredEntry c.cpu).mem p held)).trans grant

theorem narrow_write {base : Address} (c : Invocation base) (p : Address)
    (held : (powerScope base c.cpu).exclusive p) (grant : (poweredEntry c.cpu).mem.canWrite p 1 = true) :
    (narrowedPower base c.cpu).mem.canWrite p 1 = true :=
  ((congrArg (fun m : Arm64.Memory => m.canWrite p 1) (narrow_mem base c.cpu)).trans
    (mask_write (powerScope base c.cpu) (poweredEntry c.cpu).mem p held)).trans grant

theorem mask_input_grant {base : Address} (c : Invocation base) (p : Address)
    (hit : (Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu)).Contains p) :
    (narrowedPower base c.cpu).mem.canRead p 1 = true := by
  have original : (Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry c.cpu)).Contains p := narrow_input base c.cpu ▸ hit
  have reads : (inputArea c.cpu).Contains p := projected_input_area c ▸ hit
  have no : ¬(Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p := fun put =>
    candidate_no_input c p ⟨child_output c ▸ put, reads⟩
  exact narrow_read c p (.inl (.inr (.inr (.inr original))))
    (frame_read c p (c.readInput p reads))

theorem projected_stack_available {base : Address} (c : Invocation base) :
    944 ≤ (narrowedPower base c.cpu).sp.toNat := by
  rw [narrow_sp, (power_entry c.cpu c.pc).stack]
  exact child_stack_available c

theorem projected_return_aligned {base : Address} (c : Invocation base) :
    ((narrowedPower base c.cpu).readReg64 .lr).toNat % 4 = 0 := by
  rw [narrow_reg, (power_entry c.cpu c.pc).link, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
  rfl

theorem projected_live {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).status = .Running :=
  (view_live (powerScope base c.cpu) (poweredEntry c.cpu)).trans (power_entry_running c)

theorem projected_pc {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).pc = powAt base :=
  (view_pc (powerScope base c.cpu) (poweredEntry c.cpu)).trans (power_entry c.cpu c.pc).pc

theorem projected_aligned {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).spAligned = true :=
  (congrArg (fun p : Address => (p &&& 15#64) == 0#64) (narrow_sp base c.cpu)).trans (child_live_stack c)

theorem view_scope (base : Address) (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.scope base (view sc s) = Crypto.BlsFpPow.ARM64.Standard.scope base s := by
  unfold Crypto.BlsFpPow.ARM64.Standard.scope
  rw [view_input_area, view_output_area, view_exponent_area, view_full_stack]

theorem projected_permissions {base : Address} (c : Invocation base) :
    ScopedPermissions (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (narrowedPower base c.cpu))
      (narrowedPower base c.cpu).mem := by
  have child := view_scoped (powerScope base c.cpu) (poweredEntry c.cpu).mem
  have eq := view_scope (powAt base) (powerScope base c.cpu) (poweredEntry c.cpu)
  change ScopedPermissions (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base)
    (view (powerScope base c.cpu) (poweredEntry c.cpu))) (narrowedPower base c.cpu).mem
  rw [eq, narrow_mem]
  exact child


end Crypto.BlsFpSqrt.ARM64.Standard
