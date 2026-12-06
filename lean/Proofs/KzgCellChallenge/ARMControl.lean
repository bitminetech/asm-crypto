import Proofs.KzgCellChallenge.ARMCode
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded carry64_sub_ge)

inductive Loop
  | commitments
  | cells

def Loop.testOffset : Loop → Nat
  | .commitments => 128
  | .cells => 184

def Loop.stopOffset : Loop → Nat
  | .commitments => 180
  | .cells => 296

def Loop.limit : Loop → Reg
  | .commitments => .x22
  | .cells => .x23

def test (loop : Loop) : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x25 loop.limit .LSL 0,
   .bCond .CS (BitVec.ofNat 64 (loop.stopOffset - (loop.testOffset + 4)))]

theorem exact_tests (image : Image) (loop : Loop) :
    decodeRange image loop.testOffset 2 = some (test loop) := by
  cases image <;> cases loop <;> decide +kernel

set_option maxRecDepth 8192 in
theorem loop_test (loop : Loop) (s : State) :
    let out := runDecoded (test loop) s
    out.pc = (if (s.readReg64 loop.limit).toNat ≤ (s.readReg64 .x25).toNat then
      s.pc + BitVec.ofNat 64 (loop.stopOffset - loop.testOffset) else s.pc + 8#64) ∧
    out.mem = s.mem ∧ out.regs = s.regs ∧ out.sp = s.sp ∧ out.status = s.status := by
  cases loop <;>
    simp (config := {decide := true}) [test, Loop.testOffset, Loop.stopOffset, Loop.limit,
      runDecoded, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, ConditionHolds,
      State.readReg, State.writeReg, State.advancePC, State.setPC, State.setPState,
      carry64_sub_ge, BitVec.add_assoc]
  all_goals split <;> simp_all

end Crypto.Kzg.CellChallenge.ARM64
