import Proofs.KzgComputeBlobKzgProof.ARMWrapper

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.ChaCha20.ARM64 (execute)

def compareSize : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0

theorem capacity_effect (s : State) :
    execute capacityBranch (execute compareSize s) =
      (s.setPState (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2).setPC
        (s.pc + if (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat then 8#64 else 156#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2
  have carry : flags.c = decide ((s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x9) .LSL 0 = s.readReg64 .x9 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CC 152) (execute cmp s) = _
  rw [compare]
  change (if !flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 152#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases ok : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat <;>
    simp only [ok, decide_true, decide_false, Bool.not_true,Bool.not_false,if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

theorem status_effect (s : State) :
    execute statusBranch s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 80#64) := by
  by_cases success : s.readReg64 .x0 = 0
  · change s.regs.read 0#5 = 0#64 at success
    simp [execute, statusBranch, execInstWithSvc, State.advancePC, State.setPC, success,
      State.readReg, State.readReg64]
  · change s.regs.read 0#5 ≠ 0#64 at success
    simp [execute, statusBranch, execInstWithSvc, State.advancePC, success,
      State.readReg, State.readReg64]


theorem invalid_effect (s : State) :
    execute invalidBranch s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 160#64) := by
  by_cases success : s.readReg64 .x0 = 0
  · change s.regs.read 0#5 = 0#64 at success
    simp [execute, invalidBranch, execInstWithSvc, State.advancePC, State.setPC, success,
      State.readReg, State.readReg64]
  · change s.regs.read 0#5 ≠ 0#64 at success
    simp [execute, invalidBranch, execInstWithSvc, State.advancePC, success,
      State.readReg, State.readReg64]


end Crypto.Kzg.ComputeBlobKzgProof.ARM64
