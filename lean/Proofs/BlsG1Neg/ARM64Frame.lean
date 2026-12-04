import Proofs.BlsG1Neg.ARM64Code
import Proofs.Poly1305.ARM64Init

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (enter_code return_code saveCode enteredState restoreState restoreRegs frameMem
  restored_register savedRegister)

private def bindPointPointers (s : Arm64.State) : Arm64.State :=
  s.writeReg64 .x19 (s.readReg64 .x0) |>.writeReg64 .x20 (s.readReg64 .x1) |>.setPC (s.pc + 8#64)

def entered (s : Arm64.State) : Arm64.State := bindPointPointers (enteredState s 96#64)

set_option maxRecDepth 8192 in
theorem enter_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded entry s = entered s := by
  rw [entry, run_append, enter_code _ _ aligned frameAligned canWrite]
  simp (config := {decide := true}) [runDecoded, entered, bindPointPointers, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem entered_effect (s : Arm64.State) :
    (entered s).readReg64 .x19 = s.readReg64 .x0 ∧ (entered s).readReg64 .x20 = s.readReg64 .x1 ∧
    (entered s).mem = frameMem s 96#64 ∧ (entered s).sp = s.sp - 96#64 ∧
    (entered s).status = s.status ∧ (entered s).pc = s.pc + 36#64 := by
  simp (config := {decide := true}) [entered, bindPointPointers, enteredState, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    BitVec.add_assoc]

def returnStatus (s : Arm64.State) : Arm64.State := (s.writeReg64 .x0 0).advancePC

theorem status_effect (s : Arm64.State) : runDecoded [.moveWide .W64 .MOVZ .x0 0 0] s = returnStatus s := by
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, returnStatus, Arm64.State.writeReg]

set_option maxRecDepth 8192 in
theorem exit_effect (s ready : Arm64.State)
    (stack : ready.sp = s.sp - 96#64)
    (aligned : ready.spAligned = true)
    (read : ∀ i : Fin 12, ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, ready.mem.read64 (ready.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val)) :
    let out := runDecoded afterCall ready
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = ready.status ∧
      out.mem = ready.mem ∧ ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  rw [afterCall, run_append, status_effect, return_code (returnStatus ready) 96#64 aligned read]
  refine ⟨?_, saved 1, ?_, rfl, rfl, fun i => (restored_register _ _ i).trans (saved i)⟩
  · simp (config := {decide := true}) [returnStatus, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  · change ready.sp + 96#64 = s.sp
    rw [stack, BitVec.sub_add_cancel]

end Crypto.BlsG1Neg.ARM64
