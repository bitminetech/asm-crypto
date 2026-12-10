import Proofs.BlsFp2SignBit.ARMStandardCode
import Proofs.BlsFpCanonical.ARMEntry

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem)
open Crypto.Poly1305.ARM64 (run_append)

abbrev Word := BitVec 64

def scratch (s : State) : Word := s.sp + 96#64

def initialArgs (s : State) : State :=
  let retained := (s.writeReg64 .x19 (s.readReg64 .x1)).writeReg64 .x20 (s.readReg64 .x0)
  let pointers := (retained.writeReg64 .x0 (s.readReg64 .x0)).writeReg64 .x1 (scratch s)
  pointers.setPC (s.pc + 16#64)

def readyFirst (s : State) : State := initialArgs (enteredState s 112#64)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem first_entry (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 112#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded beforeFirst s = readyFirst s := by
  rw [beforeFirst, run_append, enter_code _ _ aligned frameAligned write, readyFirst]
  simp [initialArgs, copy, scratch, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.xzr, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    Crypto.BlsFpCanonical.ARM64.argumentAddress]

structure FirstFacts (s : State) : Prop where
  stack : (readyFirst s).sp = s.sp - 112#64
  firstDest : (readyFirst s).readReg64 .x1 = s.sp - 112#64 + 96#64
  firstInput : (readyFirst s).readReg64 .x0 = s.readReg64 .x0
  destination : (readyFirst s).readReg64 .x19 = s.readReg64 .x1
  baseInput : (readyFirst s).readReg64 .x20 = s.readReg64 .x0
  pc : (readyFirst s).pc = s.pc + 44#64
  memory : (readyFirst s).mem = frameMem s 112#64
  live : (readyFirst s).status = s.status

theorem first_facts (s : State) : FirstFacts s := by
  constructor <;>
    simp [readyFirst, initialArgs, enteredState, scratch, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x29, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc]

def readySecond (s : State) : State :=
  ((s.writeReg64 .x0 (s.readReg64 .x20 + 48#64)).writeReg64 .x1 (s.sp + 104#64)).setPC (s.pc + 8#64)

theorem second_entry (s : State) : runDecoded beforeSecond s = readySecond s := by
  simp [beforeSecond, readySecond, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
    BitVec.add_assoc, Crypto.BlsFpCanonical.ARM64.argumentAddress]

def signBase (base : Word) : Word := base + BitVec.ofInt 64 arm64SignDelta

theorem first_edge (s : State) (base : Word) (pc : s.pc = base + 44#64) :
    runDecoded [firstCall] s = (s.writeReg64 .lr (base + 48#64)).setPC (signBase base) := by
  simp [firstCall, signBase, runDecoded, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.advancePC,
    pc, arm64SignDelta, BitVec.add_assoc]

theorem second_edge (s : State) (base : Word) (pc : s.pc = base + 56#64) :
    runDecoded [secondCall] s = (s.writeReg64 .lr (base + 60#64)).setPC (signBase base) := by
  simp [secondCall, signBase, runDecoded, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.advancePC,
    pc, arm64SignDelta, BitVec.add_assoc]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
