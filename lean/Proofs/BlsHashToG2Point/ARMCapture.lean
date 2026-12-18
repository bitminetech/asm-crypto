import Proofs.BlsHashToG2Point.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsHashToG2Point.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def capture : List Instr :=
  Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ [move .x21 .x2, move .x22 .x3]

def captured (s : State) := runDecoded capture s

theorem capture_shape : slice 0 36 = capture := by decide +kernel

structure CaptureFacts (s t : State) : Prop where
  length : t.readReg64 .x2 = s.readReg64 .x2
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0
  msg : t.readReg64 .x0 = s.readReg64 .x0
  dst : t.readReg64 .x1 = s.readReg64 .x1
  work : t.readReg64 .x21 = s.readReg64 .x2
  point : t.readReg64 .x22 = s.readReg64 .x3
  stack : t.sp = s.sp - 96#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 36#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    CaptureFacts s (captured s) := by
  unfold captured capture
  rw [run_append, Crypto.HMACSHA256.ARM64.enter_code _ _ align frameAligned write]
  constructor <;>
    simp (config := {decide := true}) [enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsHashToG2Point.ARM64
