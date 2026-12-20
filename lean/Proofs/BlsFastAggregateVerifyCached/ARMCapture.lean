import Proofs.BlsFastAggregateVerifyCached.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def entryCode : List Instr :=
  callerEnter 288#12

def captured (s : State) := runDecoded entryCode s

theorem capture_shape : code.take 8 = entryCode := by decide +kernel

structure CaptureFacts (s t : State) : Prop where
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0
  key : t.readReg64 .x0 = s.readReg64 .x0
  indices : t.readReg64 .x1 = s.readReg64 .x1
  cache : t.readReg64 .x2 = s.readReg64 .x2
  message : t.readReg64 .x3 = s.readReg64 .x3
  signature : t.readReg64 .x4 = s.readReg64 .x4
  work : t.readReg64 .x5 = s.readReg64 .x5
  output : t.readReg64 .x6 = s.readReg64 .x6
  stack : t.sp = s.sp - 384#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 32#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    CaptureFacts s (captured s) := by
  unfold captured entryCode
  rw [enter_caller _ _ align frameAligned write]
  constructor <;> first | rfl | simp [reserveLocals,enteredState,State.advancePC,BitVec.sub_sub,BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64
