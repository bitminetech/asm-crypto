import Proofs.BlsFastAggregateVerifyCached.ARMRelease
import Proofs.BlsFastAggregateVerifyCached.ARMHeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Arm64 (Instr)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Wrapper (returnEvents)
def statusCode (r : Bool) : Instr :=
  .moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 r.toNat) 0

theorem status_written (r : Bool) (s : State) :
    runDecoded [statusCode r] s = (s.writeReg64 .x0 (BitVec.ofNat 64 r.toNat)).advancePC := by
  cases r <;> simp (config := {decide := true}) [statusCode,Bool.toNat,runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg, State.writeReg64,
    State.advancePC, Arm64.RegFile.write]

theorem status_event (r : Bool) (s : State) :
    instructionObservation (statusCode r) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  change (⟨s.pc, (runDecoded [statusCode r] s).pc, s.sp, (runDecoded [statusCode r] s).sp, _⟩ : InstructionObservation) = _
  rw [status_written]
  rfl

def reportOffset (r : Bool) : Nat := if r then 700 else 664

def nextOffset (r : Bool) : Nat := if r then 704 else 668

theorem status_checked (r : Bool) :
    checkStraightLine (routineImage arm64Instructions) (reportOffset r) [statusCode r] = true := by
  cases r <;> decide +kernel

def report (r : Bool) (s : State) := (s.writeReg64 .x0 (BitVec.ofNat 64 r.toNat)).advancePC

def reportEvents (r : Bool) (base top : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (reportOffset r),base + BitVec.ofNat 64 (nextOffset r),top,top,[]⟩]

theorem report_pc {base : Address} {s : State} {r : Bool}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).pc = base + BitVec.ofNat 64 (nextOffset r) := by
  change s.pc + 4#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {base : Address} (r : Bool) (s : State)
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


theorem jump_checked : checkStraightLine program 704 [.b (-36#64)] = true := by decide +kernel

theorem short_replay {base : Address} (s : State)
    (pc : s.pc = base + 704#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [⟨base+704#64,base+668#64,s.sp,s.sp,[]⟩]
      (s.setPC (base+668#64)) := by
  have run : runDecoded [.b (-36#64)] s = s.setPC (base+668#64) := by
    change s.setPC (s.pc + (-36#64)) = _
    rw [pc,BitVec.add_assoc]
    rfl
  have ok : (runDecoded [.b (-36#64)] s).status = .Running := by rw [run];exact live
  obtain ⟨events,path⟩ := fragment_replay jump_checked pc loaded ok
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted jump_checked)
  rw [replay_observes path,run] at linked
  have trace : instructionObservation (.b (-36#64)) s =
      ⟨base+704#64,base+668#64,s.sp,s.sp,[]⟩ := by
    simp (config := {decide := true}) [instructionObservation,Crypto.ARM64.Imported.dataAccesses,
      Arm64.execInstWithSvc,State.setPC,pc,BitVec.add_assoc]
  rw [← trace]
  exact linked

#print axioms status_written
#print axioms status_event
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms jump_checked
#print axioms short_replay

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
