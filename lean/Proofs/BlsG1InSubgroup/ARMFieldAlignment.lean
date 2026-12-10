import Proofs.BlsG1InSubgroup.ARMFieldInvocation

set_option maxRecDepth 14000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.BlsG1InSubgroup.Image (arm64BetaDelta)

private theorem align_add (k : Nat) (divides : k ∣ 2 ^ 64) {a b : Word}
    (alignedA : a.toNat % k = 0) (alignedB : b.toNat % k = 0) :
    (a + b).toNat % k = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, alignedA, alignedB]
  simp

private theorem sp_mod8 {s : State} (aligned : s.spAligned = true) :
    s.sp.toNat % 8 = 0 := by
  have h : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have val := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at val
  change s.sp.toNat &&& (2^4-1) = 0 at val
  rw [Nat.and_two_pow_sub_one_eq_mod] at val
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_iff_mod_eq_zero.mpr val))

def alignedOperand : Operand → Bool
  | .input off | .stack off => (off.zeroExtend 64).toNat % 8 == 0
  | .beta => true

private theorem aligned_sites :
    (xCalls ++ yCalls).all (fun (step, site) =>
      (alignedOperand step.left && alignedOperand step.right) &&
        ((step.result.zeroExtend 64).toNat % 8 == 0) &&
        ((BitVec.ofNat 64 (site + 4)).toNat % 4 == 0)) = true := by
  decide +kernel

private theorem operand_aligned {base : Word} {s : State}
    (op : Operand) (off : alignedOperand op = true)
    (stack : s.sp.toNat % 8 = 0) (point : (s.readReg64 .x19).toNat % 8 = 0)
    (beta : (betaLiteral base).base.toNat % 8 = 0) :
    (op.location base s).toNat % 8 = 0 := by
  cases op with
  | input o => exact align_add 8 (by decide) point (beq_iff_eq.mp off)
  | stack o => exact align_add 8 (by decide) stack (beq_iff_eq.mp off)
  | beta => exact beta

theorem field_alignment {step : FieldStep} {site : Nat} {base : Word} {s entered : State}
    (member : (step, site) ∈ xCalls ++ yCalls) (entry : FieldEntered step site base s entered)
    (stack : s.spAligned = true) (point : (s.readReg64 .x19).toNat % 8 = 0)
    (beta : (betaLiteral base).base.toNat % 8 = 0)
    (code : base.toNat % 4 = 0) :
    FieldAlignment entered := by
  obtain ⟨argsAndResult, link⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp aligned_sites _ member)
  obtain ⟨args, result⟩ := Bool.and_eq_true_iff.mp argsAndResult
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp args
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [entry.dst]; exact align_add 8 (by decide) (sp_mod8 stack) (beq_iff_eq.mp result)
  · rw [entry.left]; exact operand_aligned _ left (sp_mod8 stack) point beta
  · rw [entry.right]; exact operand_aligned _ right (sp_mod8 stack) point beta
  · change ((entered.sp &&& 15#64) == 0#64) = true
    rw [entry.sp]
    exact stack
  · rw [entry.lr]; exact align_add 4 (by decide) code (beq_iff_eq.mp link)

end Crypto.BlsG1InSubgroup.ARM64
