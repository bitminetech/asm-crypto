import Proofs.KzgBlobToPoly.ARMInvocation

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.ChaCha20.ARM64 (execute)

def tested (s : State) := runDecoded testIndex s

theorem test_effect (s : State) :
    tested s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x22) (~~~s.readReg64 .x21) true).2).setPC
        (s.pc + if (s.readReg64 .x21).toNat ≤ (s.readReg64 .x22).toNat then 32#64 else 8#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x22) (~~~s.readReg64 .x21) true).2
  have carry : flags.c = decide ((s.readReg64 .x21).toNat ≤ (s.readReg64 .x22).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x22 .x21 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x22) (~~~shiftVal .W64 (s.readReg64 .x21) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x22) (~~~shiftVal .W64 (s.readReg64 .x21) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x21) .LSL 0 = s.readReg64 .x21 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CS 28) (execute cmp s) = _
  rw [compare]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 28#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases done : (s.readReg64 .x21).toNat ≤ (s.readReg64 .x22).toNat <;>
    simp only [done, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

def arguments (s : State) := runDecoded operands s

theorem arguments_effect (s : State) :
    arguments s =
      ((s.writeReg64 .x0 (s.readReg64 .x19 + (s.readReg64 .x22 <<< 5))).writeReg64
        .x1 (s.readReg64 .x20 + (s.readReg64 .x22 <<< 5))).setPC (s.pc + 8#64) := by
  simp (config := {decide := true}) [arguments, operands, runDecoded, execInstWithSvc,
    execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_add, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x22, BitVec.add_assoc]

theorem status_effect (s : State) :
    execute testStatus s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 16#64) := by
  by_cases success : s.readReg64 .x0 = 0
  · change s.regs.read 0#5 = 0#64 at success
    simp [execute, testStatus, execInstWithSvc, State.advancePC, State.setPC, success,
      State.readReg, State.readReg64]
  · change s.regs.read 0#5 ≠ 0#64 at success
    simp [execute, testStatus, execInstWithSvc, State.advancePC, success,
      State.readReg, State.readReg64]

theorem index_shift (i : Nat) : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 5) = BitVec.ofNat 64 32 by decide +kernel,
    ← BitVec.ofNat_mul, Nat.mul_comm]

def advanced (s : State) := runDecoded increment s

theorem advance_effect (s : State) :
    advanced s = (s.writeReg64 .x22 (s.readReg64 .x22 + 1#64)).setPC (s.pc - 24#64) := by
  simp (config := {decide := true}) [advanced, increment, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    Reg.x22, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.Kzg.BlobToPoly.ARM64
