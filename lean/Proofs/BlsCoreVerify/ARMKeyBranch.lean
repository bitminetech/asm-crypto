import Proofs.BlsCoreVerify.ARMRelease
import Proofs.BlsCoreVerify.ARMArrival
import Proofs.BlsFp2Sqrt.ARMBranch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerify.ARM64.Wrapper.Key

open Crypto.BlsCoreVerify.Image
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

def statusOffset : Nat := 104
def statusBranch : Arm64.Instr :=
  .cbz .W64 true .x0 160
def failureCode : Address := 5

def nextOffset (ok : Bool) : Nat := if ok then statusOffset + 4 else 264

theorem status_checked : checkStraightLine (routineImage arm64Instructions) (statusOffset) [statusBranch] = true := by
  decide +kernel

theorem route_status (base : Address) (ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset)) (status : s.readReg64 .x0 = if ok then 0#64 else failureCode) :
    execute (statusBranch) s = s.setPC (base + BitVec.ofNat 64 (nextOffset ok)) := by
  rw [statusBranch, compare_branch_state, status]
  cases ok <;> simp [statusOffset, failureCode, nextOffset, State.advancePC, State.setPC, pc, BitVec.add_assoc]

def branchEvents (base sp : Address) (ok : Bool) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (statusOffset), base + BitVec.ofNat 64 (nextOffset ok), sp, sp, []⟩]

theorem status_replay {base : Address} (ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset))
    (status : s.readReg64 .x0 = if ok then 0#64 else failureCode)
    (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (branchEvents base s.sp ok)
      (s.setPC (base + BitVec.ofNat 64 (nextOffset ok))) := by
  have checked := status_checked
  have done := route_status base ok s pc status
  have running : (Crypto.ARM64.Imported.runDecoded [statusBranch] s).status = .Running := by
    change (Crypto.ChaCha20.ARM64.execute (statusBranch) s).status = _
    rw [done]
    exact live
  obtain ⟨events,path⟩ := fragment_replay checked pc image running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted checked)
  rw [replay_observes path] at linked
  change LinkedExecution (imageAt base) s [instructionObservation (statusBranch) s]
    (Crypto.ChaCha20.ARM64.execute (statusBranch) s) at linked
  rw [done] at linked
  have step : [instructionObservation (statusBranch) s] = branchEvents base s.sp ok := by
    change [(⟨s.pc,(Crypto.ChaCha20.ARM64.execute (statusBranch) s).pc,
      s.sp,(Crypto.ChaCha20.ARM64.execute (statusBranch) s).sp,[]⟩ : InstructionObservation)] = _
    rw [done,pc]
    rfl
  rw [step] at linked
  exact linked

#print axioms status_checked
#print axioms route_status
#print axioms status_replay

end Crypto.BlsCoreVerify.ARM64.Wrapper.Key
