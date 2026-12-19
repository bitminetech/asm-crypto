import Proofs.KzgVerifyImpl.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def entryCode : List Instr :=
  Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ [move .x19 .x0, move .x20 .x1, move .x21 .x2,
    Crypto.Poly1305.ARM64.addImm .x22 .x20 384]

def captured (s : State) := runDecoded entryCode s

theorem capture_shape : code.take 11 = entryCode := by decide +kernel

structure CaptureFacts (s t : State) : Prop where
  savedSetup : t.readReg64 .x19 = s.readReg64 .x0
  savedArea : t.readReg64 .x20 = s.readReg64 .x1
  inputValid : t.readReg64 .x2 = s.readReg64 .x2
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0
  setup : t.readReg64 .x0 = s.readReg64 .x0
  area : t.readReg64 .x1 = s.readReg64 .x1
  output : t.readReg64 .x21 = s.readReg64 .x2
  pairs : t.readReg64 .x22 = s.readReg64 .x1 + 384#64
  stack : t.sp = s.sp - 96#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 44#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    CaptureFacts s (captured s) := by
  unfold captured entryCode
  rw [run_append, Crypto.HMACSHA256.ARM64.enter_code _ _ align frameAligned write]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.addImm, Arm64.execAddSubImm, Arm64.evalAddSub,
      Crypto.ARM64.Imported.addWithCarry64_add, enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.Kzg.VerifyImpl.ARM64
