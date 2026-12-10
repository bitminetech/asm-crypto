import Proofs.BlsG1Neg.ARM64ActualInput
import Proofs.BlsG1Neg.ARM64Frame

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller run_append)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs restored_register savedRegister)
open Crypto.BlsG1Neg.ARM64 (Word returnStatus status_effect)

def complete (s : Arm64.State) := runDecoded afterCall (afterFp s)

structure ReturnGrants (initial ready : Arm64.State) : Prop where
  stack : ready.sp = initial.sp - 144#64
  aligned : ((ready.sp + 48#64) &&& 15#64 == 0#64) = true
  read : ∀ i : Fin 12, ready.mem.canRead (ready.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ i : Fin 12, ready.mem.read64 (ready.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

set_option maxRecDepth 8192 in
theorem return_effect (initial ready : Arm64.State) (g : ReturnGrants initial ready) :
    let out := runDecoded afterCall ready
    out.readReg64 .x0 = 0#64 ∧ out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧
      out.status = ready.status ∧ out.mem = ready.mem ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val) := by
  have code : afterCall = [.moveWide .W64 .MOVZ .x0 0 0] ++ callerLeave 48 := rfl
  rw [code, run_append, status_effect, leave_caller (returnStatus ready) 48 g.aligned g.read]
  refine ⟨?_, g.saved 1, ?_, rfl, rfl, fun i => (restored_register _ _ i).trans (g.saved i)⟩
  · simp (config := {decide := true}) [returnStatus, releaseLocals, restoreState, restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  · change ready.sp + 48#64 + 96#64 = initial.sp
    rw [g.stack]
    bv_decide

#print axioms return_effect
end Crypto.BlsG1Neg.ARM64Actual
