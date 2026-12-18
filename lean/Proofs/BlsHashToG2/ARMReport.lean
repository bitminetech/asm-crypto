import Proofs.BlsHashToG2.ARMShort
import Proofs.BlsHashToG2.ARMHeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Wrapper (reportOffset returnOffset returnEvents)

def report (r : Report) (s : State) := (s.writeReg64 .x0 (BitVec.ofNat 64 r.value)).advancePC

def reportEvents (r : Report) (base top : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (reportOffset r),base + BitVec.ofNat 64 (returnOffset r),top,top,[]⟩]

theorem report_pc {base : Address} {s : State} {r : Report}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).pc = base + BitVec.ofNat 64 (returnOffset r) := by
  change s.pc + 4#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

theorem report_replay {base : Address} (r : Report) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (reportEvents r base s.sp) (report r s) := by
  have checked := Wrapper.status_checked r
  have done : (runDecoded [statusCode r] s).status = .Running := by rw [status_written];exact live
  obtain ⟨ev,run⟩ := fragment_replay checked pc loaded done
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted checked)
  rw [replay_observes run,status_written] at path
  change LinkedExecution (imageAt base) s [Crypto.ARM64.Imported.instructionObservation (statusCode r) s]
    (report r s) at path
  rw [status_event,pc,BitVec.add_assoc,← BitVec.ofNat_add] at path
  exact path

theorem report_return {base : Address} {fast : Bool} (r : Report) {a s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (exit : Exit fast a (report r s)) :
    LinkedExecution (imageAt base) s (reportEvents r base s.sp ++
      returnEvents (base + BitVec.ofNat 64 (returnOffset r)) s.sp (a.readReg64 .lr))
      (returned (report r s)) := by
  have back := Wrapper.release r exit (report_pc pc) loaded
  rw [report_pc pc] at back
  exact (report_replay r s pc loaded exit.live).append back

#print axioms report_pc
#print axioms report_replay
#print axioms report_return

end Crypto.BlsHashToG2.ARM64.Stages
