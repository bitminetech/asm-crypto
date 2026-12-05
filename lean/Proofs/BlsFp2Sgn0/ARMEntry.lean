import Proofs.BlsFp2Sgn0.ARMCode
import Proofs.BlsFpCanonical.ARMEntry

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem)
open Crypto.Poly1305.ARM64 (run_append)

abbrev Word := BitVec 64

def allocated (s : State) : State := (s.writeReg64 .sp (s.sp - 48#64)).setPC (s.pc + 4#64)

def initialArgs (s : State) : State :=
  let retained := (s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)
  let pointers := (retained.writeReg64 .x0 s.sp).writeReg64 .x1 (s.readReg64 .x1)
  pointers.setPC (s.pc + 16#64)

def readyFirst (s : State) : State := initialArgs (allocated (enteredState s 96#64))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem first_entry (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded beforeFirst s = readyFirst s := by
  have split : beforeFirst = Crypto.HMACSHA256.ARM64.saveCode 96#64 ++
      ([.addSubImm .W64 .SUB .sp .sp 48 false] ++ ([copy .x19 .x0, copy .x20 .x1] ++ arguments 0)) := by
    simp only [beforeFirst, List.append_assoc, List.cons_append, List.nil_append]
  rw [split, run_append, enter_code _ _ aligned frameAligned write, run_append, readyFirst]
  have allocate (u : State) :
      runDecoded [.addSubImm .W64 .SUB .sp .sp 48 false] u = allocated u :=
    Crypto.BlsFpCanonical.ARM64.allocate u
  rw [allocate]
  simp [initialArgs, copy, arguments, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.xzr, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    Crypto.BlsFpCanonical.ARM64.argumentAddress]

structure FirstFacts (s : State) : Prop where
  stack : (readyFirst s).sp = s.sp - 144#64
  firstDest : (readyFirst s).readReg64 .x0 = s.sp - 144#64
  firstInput : (readyFirst s).readReg64 .x1 = s.readReg64 .x1
  destination : (readyFirst s).readReg64 .x19 = s.readReg64 .x0
  baseInput : (readyFirst s).readReg64 .x20 = s.readReg64 .x1
  pc : (readyFirst s).pc = s.pc + 48#64
  memory : (readyFirst s).mem = frameMem s 96#64
  live : (readyFirst s).status = s.status

theorem first_facts (s : State) : FirstFacts s := by
  constructor <;>
    simp [readyFirst, initialArgs, enteredState, allocated, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x29, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, BitVec.sub_sub]

def canonicalBase (base : Word) : Word := base + BitVec.ofInt 64 arm64CanonicalDelta

theorem first_edge (s : State) (base : Word) (pc : s.pc = base + 48#64) :
    runDecoded [firstCall] s = (s.writeReg64 .lr (base + 52#64)).setPC (canonicalBase base) := by
  simp [firstCall, canonicalBase, runDecoded, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.advancePC,
    pc, arm64CanonicalDelta, BitVec.add_assoc]

theorem second_edge (s : State) (base : Word) (pc : s.pc = base + 120#64) :
    runDecoded [secondCall] s = (s.writeReg64 .lr (base + 124#64)).setPC (canonicalBase base) := by
  simp [secondCall, canonicalBase, runDecoded, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.advancePC,
    pc, arm64CanonicalDelta, BitVec.add_assoc]

end Crypto.BlsFp2Sgn0.ARM64
