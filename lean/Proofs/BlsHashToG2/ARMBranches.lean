import Proofs.BlsHashToG2.ARMReduce
import Proofs.BlsFp2Sqrt.ARMBranch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG1Double.ARM64 (compare)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def statusBranch : Arm64.Instr := .cbz .W64 true .x0 156

def nextOffset (ok : Bool) : Nat := if ok then 104 else 256

theorem status_checked : checkStraightLine (routineImage arm64Instructions) 100 [statusBranch] = true := by
  decide +kernel

theorem route_status (base : Address) (ok : Bool) (s : State)
    (pc : s.pc = base + 100#64) (status : s.readReg64 .x0 = if ok then 0#64 else 10#64) :
    execute statusBranch s = s.setPC (base + BitVec.ofNat 64 (nextOffset ok)) := by
  rw [statusBranch, compare_branch_state, status]
  cases ok <;> simp [nextOffset, State.advancePC, State.setPC, pc, BitVec.add_assoc]

def branchEvents (base sp : Address) (ok : Bool) : List InstructionObservation :=
  [⟨base + 100#64, base + BitVec.ofNat 64 (nextOffset ok), sp, sp, []⟩]

theorem status_replay {base : Address} (ok : Bool) (s : State)
    (pc : s.pc = base + 100#64)
    (status : s.readReg64 .x0 = if ok then 0#64 else 10#64)
    (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (branchEvents base s.sp ok)
      (s.setPC (base + BitVec.ofNat 64 (nextOffset ok))) := by
  have checked := status_checked
  have done := route_status base ok s pc status
  have running : (Crypto.ARM64.Imported.runDecoded [statusBranch] s).status = .Running := by
    change (Crypto.ChaCha20.ARM64.execute statusBranch s).status = _
    rw [done]
    exact live
  obtain ⟨events,path⟩ := fragment_replay checked pc image running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted checked)
  rw [replay_observes path] at linked
  change LinkedExecution (imageAt base) s [instructionObservation statusBranch s]
    (Crypto.ChaCha20.ARM64.execute statusBranch s) at linked
  rw [done] at linked
  have step : [instructionObservation statusBranch s] = branchEvents base s.sp ok := by
    change [(⟨s.pc,(Crypto.ChaCha20.ARM64.execute statusBranch s).pc,
      s.sp,(Crypto.ChaCha20.ARM64.execute statusBranch s).sp,[]⟩ : InstructionObservation)] = _
    rw [done,pc]
    rfl
  rw [step] at linked
  exact linked

private theorem cmp_zero (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have sum : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    rw [← BitVec.add_assoc, BitVec.setWidth_add _ _ (by decide)]
    change 0#64 + (w.setWidth 65).setWidth 64 = w
    rw [BitVec.zero_add,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, sum]

private theorem cmp_effect (s : State) : (execute compare s).pstate.z = (s.readReg64 .x9 == 0#64) := by
  have cmp := cmp_zero (s.readReg64 .x9)
  change some (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551615#64 true).2.z = _ at cmp
  change (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551615#64 true).2.z = _
  exact Option.some.inj cmp


def zCheck : List Arm64.Instr := [compare,.bCond .EQ 100]

theorem z_checked : checkStraightLine (routineImage arm64Instructions) 184 zCheck = true := by
  decide +kernel

def zNext (s : State) :=
  (execute compare s).setPC (s.pc + if s.readReg64 .x9 = 0#64 then 104#64 else 8#64)

theorem route_z (s : State) : runDecoded zCheck s = zNext s := by
  let mid := execute compare s
  have pc : mid.pc = s.pc + 4#64 := rfl
  have z : mid.pstate.z = (s.readReg64 .x9 == 0#64) := cmp_effect s
  change execute (.bCond .EQ 100) mid = mid.setPC _
  simp [execute, Arm64.execInstWithSvc, Arm64.ConditionHolds, pc,z,
    State.advancePC,State.setPC,BitVec.add_assoc]
  split <;> rfl

#print axioms status_checked
#print axioms route_status
#print axioms status_replay
#print axioms z_checked
#print axioms route_z

end Crypto.BlsHashToG2.ARM64.Stages
