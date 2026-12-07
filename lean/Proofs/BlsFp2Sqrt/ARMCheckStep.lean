import Proofs.BlsFp2Sqrt.ARMCounter

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)

def readComparison (s : State) : BitVec 64 :=
  s.mem.read64 (s.readReg64 .x13) ^^^ s.mem.read64 (s.readReg64 .x14)

def compared (s : State) : State :=
  s.writeReg64 .x13 (s.readReg64 .x13 + 8#64)
    |>.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x13))
    |>.writeReg64 .x14 (s.readReg64 .x14 + 8#64)
    |>.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x14))
    |>.writeReg64 .x9 (readComparison s)
    |>.writeReg64 .x15 (s.readReg64 .x15 ||| readComparison s)
    |>.setPC (s.pc + 16#64)

def checkPrefix : List Instr := checkPair.take 4

theorem prefix_state (s : State) (left : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (right : s.mem.canRead (s.readReg64 .x14) 8 = true) :
    runDecoded checkPrefix s = compared s := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at left right
  simp (config := {decide := true}) [compared, readComparison, checkPrefix, checkPair, loadAdvance,
    accumulate, runDecoded, execInstWithSvc, execLdr, execLogicalShift, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, evalLogical, shiftVal, shift64,
    Memory.readSized, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, left, right, BitVec.add_assoc]

theorem pair_state (s : State) (left : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (right : s.mem.canRead (s.readReg64 .x14) 8 = true) :
    runDecoded checkPair s =
      ((compared s).writeReg64 .x16 (s.readReg64 .x16 - 1#64)).setPC
        (if s.readReg64 .x16 = 1#64 then s.pc + 24#64 else s.pc) := by
  rw [show checkPair = checkPrefix ++ tail (-20#64) by decide +kernel, run_append,
    prefix_state s left right, tail_state]
  have counter : (compared s).readReg64 .x16 = s.readReg64 .x16 := rfl
  have pc : (compared s).pc = s.pc + 16#64 := rfl
  rw [counter, pc]
  split <;> simp [BitVec.add_assoc]

end Crypto.BlsFp2Sqrt.ARM64
