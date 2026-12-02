import Proofs.AES128CTR.RISCV64BitsliceLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

def Op.registerTarget : Op → Option Reg
  | .core op => op.target
  | .loadUnsignedWord dst .. | .setIfZero dst .. | .xorImmediate dst .. => some dst
  | .branchNonnegative .. => none

theorem Op.keeps_register (op : Op) (s : CPU) (r : Reg) (outside : op.registerTarget ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core plain => exact plain.keeps_register s r outside
  | loadUnsignedWord dst | setIfZero dst | xorImmediate dst =>
    have keep : r ≠ dst := fun equal => outside (by rw [equal]; rfl)
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Op.step, Crypto.RISCV64.reg_put, keep, zero]
  | branchNonnegative =>
    simp only [Op.step]
    split <;> rfl

theorem run_keeps_register (code : List Op) (s : CPU) (r : Reg)
    (outside : ∀ op ∈ code, op.registerTarget ≠ some r) : (runDecoded code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons first tail ih =>
    exact (ih (first.step s) (fun op there => outside op (List.mem_cons_of_mem _ there))).trans
      (first.keeps_register s r (outside first (List.mem_cons_self ..)))

private theorem mask_preserves_saved_reg (s : CPU) (r : Reg) (saved : r = 18#5 ∨ r = 19#5 ∨ r = 20#5) :
    (runDecoded maskSetupCode s).reg r = s.reg r := by
  apply run_keeps_register
  have all : maskSetupCode.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
    rcases saved with rfl | rfl | rfl <;> decide +kernel
  intro op present
  exact of_decide_eq_true (List.all_eq_true.mp all op present)

private theorem core_preserves_saved_reg (s : CPU) (r : Reg) (saved : r = 18#5 ∨ r = 19#5 ∨ r = 20#5) :
    (executeBitsliceCore s).reg r = s.reg r := by
  let initialized := runDecoded maskSetupCode s
  let loaded := runDecoded loadLanes initialized
  let transformed := transformBitslice loaded
  obtain ⟨_, loadedRegs, _, _⟩ := load_lanes_effect initialized
  have masks : TransposeMasks loaded := (mask_setup_values s).transport (fun r outside => loadedRegs r outside.2)
  obtain ⟨_, kept, _, _⟩ := transform_bitslice_effect loaded masks
  obtain ⟨_, stores, _⟩ := store_lanes_effect transformed
  have outside : OutsideTransposeRegisters r := by
    rcases saved with rfl | rfl | rfl <;> unfold OutsideTransposeRegisters <;> decide +kernel
  have stable : (runDecoded storeLanes transformed).reg r = transformed.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [stores]
  exact stable.trans ((kept _ outside).trans ((loadedRegs _ outside.2).trans (mask_preserves_saved_reg s r saved)))

theorem bitslice_keeps_saved_reg (s : CPU) (r : Reg) (saved : r = 18#5 ∨ r = 19#5 ∨ r = 20#5) :
    (executeBitslice s).reg r = s.reg r := by
  let opened := runDecoded leafEnterCode s
  let transposed := executeBitsliceCore opened
  have enter : opened.reg r = s.reg r := by
    apply run_keeps_register
    have all : leafEnterCode.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
      rcases saved with rfl | rfl | rfl <;> decide +kernel
    intro op present
    exact of_decide_eq_true (List.all_eq_true.mp all op present)
  have leave : (runDecoded leafLeaveCode transposed).reg r = transposed.reg r := by
    apply run_keeps_register
    have all : leafLeaveCode.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
      rcases saved with rfl | rfl | rfl <;> decide +kernel
    intro op present
    exact of_decide_eq_true (List.all_eq_true.mp all op present)
  exact leave.trans ((core_preserves_saved_reg opened r saved).trans enter)

theorem bitslice_keeps_s2 (s : CPU) : (executeBitslice s).reg 18#5 = s.reg 18#5 :=
  bitslice_keeps_saved_reg s 18#5 (Or.inl rfl)

end Crypto.AES128CTR.RISCV64
