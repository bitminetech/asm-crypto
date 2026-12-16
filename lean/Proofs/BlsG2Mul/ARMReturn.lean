import Proofs.BlsG2Mul.ARMCalls
import Proofs.BlsG1Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister restored_register restoreState)

def returned (s : State) := runDecoded (callerLeave 576) s

theorem return_checked : checkStraightLine (Crypto.Poly1305.ARM64.routineImage Crypto.BlsG2MulProfileImage.arm64Instructions) 544 (callerLeave 576) = true := by decide +kernel

theorem return_effect {initial s : State}
    (stack : s.sp = initial.sp-672#64) (live : s.status = .Running)
    (aligned : ((s.sp+576#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : _root_.Fin 12, s.mem.canRead (s.sp+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true)
    (saved : ∀ i : _root_.Fin 12, s.mem.read64 (s.sp+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) =
      initial.readReg64 (savedRegister i.val)) :
    Crypto.BlsG1Double.ARM64.ReturnFacts initial (returned s) ∧ (returned s).mem = s.mem := by
  have state : returned s = restoreState (releaseLocals s 576) 96#64 := leave_caller s 576 aligned readable
  have released : (releaseLocals s 576).sp = initial.sp-96#64 := by
    change s.sp+576#64 = _; rw [stack]; bv_omega
  have holds (i : _root_.Fin 12) : (releaseLocals s 576).mem.read64
      ((releaseLocals s 576).sp+BitVec.ofNat 64 (8*(i.val : Nat))) = initial.readReg64 (savedRegister i.val) := by
    change s.mem.read64 (s.sp+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) = _
    exact saved i
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> rw [state]
  · exact holds 1
  · change (releaseLocals s 576).sp+96#64 = initial.sp
    rw [released,BitVec.sub_add_cancel]
  · exact live
  · exact fun i => (restored_register _ _ i).trans (holds i)
  · rfl



def zeroStatus : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]

theorem zero_status_code :
    checkStraightLine (Crypto.Poly1305.ARM64.routineImage Crypto.BlsG2MulProfileImage.arm64Instructions)
      540 zeroStatus = true := by decide +kernel

theorem zero_status_effect (s : State) :
    let t := runDecoded zeroStatus s
    t.readReg64 .x0 = 0#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.status = s.status ∧ t.pc = s.pc+4#64 := by
  simp (config := {decide := true}) [zeroStatus, runDecoded, execInstWithSvc, execMoveWide,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
    RegFile.read, RegFile.write]

#print axioms return_checked
#print axioms return_effect
#print axioms zero_status_code
#print axioms zero_status_effect
end Crypto.BlsG2Mul.ARM64
