import Proofs.KzgVerifyBlobKzgProof.ARMRelease
import Proofs.KzgVerifyBlobKzgProof.ARMGateReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Arm64 (Instr)
open Crypto.Baseline (Address)
open Crypto.BlsHashToG2Point.ARM64 (returned)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.KzgVerifyBlobKzgProof.Image
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Wrapper (returnEvents)
def statusCode (r : Route) : Instr :=
  .moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 r.toNat) 0

theorem status_written (r : Route) (s : State) :
    runDecoded [statusCode r] s = (s.writeReg64 .x0 (BitVec.ofNat 64 r.toNat)).advancePC := by
  cases r <;> simp (config := {decide := true}) [statusCode,Route.toNat,runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg, State.writeReg64,
    State.advancePC, Arm64.RegFile.write]

theorem status_event (r : Route) (s : State) :
    instructionObservation (statusCode r) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  change (⟨s.pc, (runDecoded [statusCode r] s).pc, s.sp, (runDecoded [statusCode r] s).sp, _⟩ : InstructionObservation) = _
  rw [status_written]
  rfl

def reportOffset (r : Route) : Nat := match r with
  | .accepted => 216
  | .tooSmall => 248
  | .commitment => 280
  | .proof => 312

theorem status_checked (r : Route) :
    checkStraightLine (routineImage arm64Instructions) (reportOffset r) [statusCode r] = true := by
  cases r <;> decide +kernel

def report (r : Route) (s : State) := (s.writeReg64 .x0 (BitVec.ofNat 64 r.toNat)).advancePC

def reportEvents (r : Route) (base top : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (reportOffset r),base + BitVec.ofNat 64 (Wrapper.epilogue r),top,top,[]⟩]

theorem report_pc {base : Address} {s : State} {r : Route}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).pc = base + BitVec.ofNat 64 (Wrapper.epilogue r) := by
  change s.pc + 4#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {base : Address} (r : Route) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (reportEvents r base s.sp) (report r s) := by
  have checked := status_checked r
  have done : (runDecoded [statusCode r] s).status = .Running := by rw [status_written];exact live
  obtain ⟨ev,run⟩ := fragment_replay checked pc loaded done
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted checked)
  rw [replay_observes run,status_written] at path
  change LinkedExecution (imageAt base) s [Crypto.ARM64.Imported.instructionObservation (statusCode r) s]
    (report r s) at path
  rw [status_event,pc,BitVec.add_assoc,← BitVec.ofNat_add] at path
  cases r <;> exact path

theorem report_return {base : Address} {fast : Bool} (r : Route) {a s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (exit : Exit fast a (report r s)) :
    LinkedExecution (imageAt base) s (reportEvents r base s.sp ++
      returnEvents (base + BitVec.ofNat 64 (Wrapper.epilogue r)) s.sp (a.readReg64 .lr))
      (returned (report r s)) := by
  have back := Wrapper.release r exit (report_pc pc) loaded
  rw [report_pc pc] at back
  exact (report_replay r s pc loaded exit.live).append back

#print axioms status_written
#print axioms status_event
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms report_return

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
