import Proofs.BlsCoreVerifyPoint.ARMRelease
import Proofs.BlsCoreVerifyPoint.ARMArrival
import Proofs.BlsFp2Sqrt.ARMBranch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.ARM64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def statusOffset (second : Bool) : Nat := if second then 204 else 68
def statusBranch (second : Bool) : Arm64.Instr :=
  .cbz .W64 true .x0 (if second then 124 else 260)
def failureCode (second : Bool) : Address := if second then 10 else 10

def nextOffset (second ok : Bool) : Nat := if ok then statusOffset second + 4 else 328

theorem status_checked (second : Bool) : checkStraightLine (routineImage arm64Instructions) (statusOffset second) [statusBranch second] = true := by
  cases second <;> decide +kernel

theorem route_status (base : Address) (second ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second)) (status : s.readReg64 .x0 = if ok then 0#64 else failureCode second) :
    execute (statusBranch second) s = s.setPC (base + BitVec.ofNat 64 (nextOffset second ok)) := by
  rw [statusBranch, compare_branch_state, status]
  cases second <;> cases ok <;> simp [statusOffset, failureCode, nextOffset, State.advancePC, State.setPC, pc, BitVec.add_assoc]

def branchEvents (base sp : Address) (second ok : Bool) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (statusOffset second), base + BitVec.ofNat 64 (nextOffset second ok), sp, sp, []⟩]

theorem status_replay {base : Address} (second ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (status : s.readReg64 .x0 = if ok then 0#64 else failureCode second)
    (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (branchEvents base s.sp second ok)
      (s.setPC (base + BitVec.ofNat 64 (nextOffset second ok))) := by
  have checked := status_checked second
  have done := route_status base second ok s pc status
  have running : (Crypto.ARM64.Imported.runDecoded [statusBranch second] s).status = .Running := by
    change (Crypto.ChaCha20.ARM64.execute (statusBranch second) s).status = _
    rw [done]
    exact live
  obtain ⟨events,path⟩ := fragment_replay checked pc image running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted checked)
  rw [replay_observes path] at linked
  change LinkedExecution (imageAt base) s [instructionObservation (statusBranch second) s]
    (Crypto.ChaCha20.ARM64.execute (statusBranch second) s) at linked
  rw [done] at linked
  have step : [instructionObservation (statusBranch second) s] = branchEvents base s.sp second ok := by
    change [(⟨s.pc,(Crypto.ChaCha20.ARM64.execute (statusBranch second) s).pc,
      s.sp,(Crypto.ChaCha20.ARM64.execute (statusBranch second) s).sp,[]⟩ : InstructionObservation)] = _
    rw [done,pc]
    rfl
  rw [step] at linked
  exact linked

#print axioms status_checked
#print axioms route_status
#print axioms status_replay

end Crypto.BlsCoreVerifyPoint.ARM64.Wrapper
