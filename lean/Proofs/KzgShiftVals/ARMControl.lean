import Proofs.KzgShiftVals.ARMInvocation

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.ChaCha20.ARM64 (execute)

def tested (s : State) := runDecoded testIndex s

theorem test_effect (s : State) :
    tested s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x22) (~~~s.readReg64 .x20) true).2).setPC
        (s.pc + if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x22).toNat then 84#64 else 8#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x22) (~~~s.readReg64 .x20) true).2
  have carry : flags.c = decide ((s.readReg64 .x20).toNat ≤ (s.readReg64 .x22).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x22 .x20 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x22) (~~~shiftVal .W64 (s.readReg64 .x20) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x22) (~~~shiftVal .W64 (s.readReg64 .x20) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x20) .LSL 0 = s.readReg64 .x20 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CS 80) (execute cmp s) = _
  rw [compare]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 80#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases done : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x22).toNat <;>
    simp only [done, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

def valueArguments (s : State) := runDecoded valueOperands s

def powerArguments (s : State) := runDecoded powerOperands s

structure Setup (s t : State) (out a b : Word) : Prop where
  left : t.readReg64 .x0 = out
  right : t.readReg64 .x1 = a
  destination : t.readReg64 .x2 = b
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status

private theorem value_arguments_effect (s : State) :
    let addr := s.readReg64 .x19 + (s.readReg64 .x22 <<< 5)
    valueArguments s =
      (((s.writeReg64 .x0 addr).writeReg64 .x1 s.sp).writeReg64 .x2 (s.sp + 32#64)).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [valueArguments, valueOperands, move, runDecoded, execInstWithSvc,
    execAddSubShift, execAddSubImm, execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64,
    addWithCarry64_add, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x22,
    BitVec.add_assoc]

private theorem power_arguments_effect (s : State) :
    powerArguments s =
      (((s.writeReg64 .x0 s.sp).writeReg64 .x1 (s.readReg64 .x21)).writeReg64 .x2 (s.sp + 32#64)).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [powerArguments, powerOperands, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1,
    Reg.x2, Reg.x21, BitVec.add_assoc]

private theorem setup_of_writes (s : State) (out a b : Word) :
    Setup s ((((s.writeReg64 .x0 out).writeReg64 .x1 a).writeReg64 .x2 b).setPC (s.pc + 12#64)) out a b := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
    simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem value_arguments (s : State) :
    let addr := s.readReg64 .x19 + (s.readReg64 .x22 <<< 5)
    Setup s (valueArguments s) addr s.sp (s.sp + 32#64) := by
  dsimp only
  rw [value_arguments_effect]
  exact setup_of_writes _ _ _ _

theorem power_arguments (s : State) :
    Setup s (powerArguments s) s.sp (s.readReg64 .x21) (s.sp + 32#64) := by
  rw [power_arguments_effect]
  exact setup_of_writes _ _ _ _

theorem index_shift (i : Nat) : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 5) = BitVec.ofNat 64 32 by decide +kernel,
    ← BitVec.ofNat_mul, Nat.mul_comm]

def advanced (s : State) := runDecoded nextIndex s

theorem advance_effect (s : State) :
    advanced s = (s.writeReg64 .x22 (s.readReg64 .x22 + 1#64)).setPC (s.pc - 76#64) := by
  simp (config := {decide := true}) [advanced, nextIndex, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    Reg.x22, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.Kzg.ShiftVals.ARM64
