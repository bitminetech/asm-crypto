import Proofs.KzgVerifyKzgProof.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.Kzg.VerifyKzgProof.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def entryCode : List Instr :=
  Crypto.HMACSHA256.ARM64.saveCode 96#64

def captured (s : State) := runDecoded entryCode s

theorem capture_shape : code.take 7 = entryCode := by decide +kernel

structure CaptureFacts (s t : State) : Prop where
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0
  settings : t.readReg64 .x0 = s.readReg64 .x0
  commitment : t.readReg64 .x1 = s.readReg64 .x1
  z : t.readReg64 .x2 = s.readReg64 .x2
  y : t.readReg64 .x3 = s.readReg64 .x3
  proof : t.readReg64 .x4 = s.readReg64 .x4
  scratch : t.readReg64 .x5 = s.readReg64 .x5
  valid : t.readReg64 .x6 = s.readReg64 .x6
  stack : t.sp = s.sp - 96#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 28#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    CaptureFacts s (captured s) := by
  unfold captured entryCode
  rw [Crypto.HMACSHA256.ARM64.enter_code _ _ align frameAligned write]
  constructor <;> rfl

#print axioms capture_shape
#print axioms capture_effect

end Crypto.Kzg.VerifyKzgProof.ARM64
