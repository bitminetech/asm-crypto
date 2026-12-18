import Proofs.BlsHashToG2Point.ARMChecked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

def branchEvents (base sp : Address) (second ok : Bool) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (statusOffset second), base + BitVec.ofNat 64 (nextOffset second ok), sp, sp, []⟩]

theorem status_replay {base : Address} (second ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (status : s.readReg64 .x0 = if ok then 0#64 else 10#64)
    (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (branchEvents base s.sp second ok)
      (s.setPC (base + BitVec.ofNat 64 (nextOffset second ok))) := by
  have checked := Wrapper.branch_checked second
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

#print axioms status_replay

end Crypto.BlsHashToG2Point.ARM64.Stages
