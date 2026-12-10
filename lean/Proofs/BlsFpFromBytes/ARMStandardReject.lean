import Proofs.BlsFpFromBytes.ARMStandardTail
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)

inductive Image where
  | parser | multiply

def imageAt (base : Word) : Image → Arm64.Program
  | .parser => codeImage base
  | .multiply => Crypto.BlsFpMul.ARM64.StandardPublic.program (multiplyBase base)

structure RejectPath {base : Word} (c : Invocation base) (before after : List InstructionObservation) : Prop where
  entryEvents : Replay (codeImage base) c.cpu (beforeTest ++ [test]) before (decided c.cpu)
  tail : Replay (codeImage base) (decided c.cpu) (tail 10) after (rejection c.cpu)
  linked : LinkedExecution (imageAt base) c.cpu (before ++ after) (rejection c.cpu)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem reject_path {base : Word} (c : Invocation base) (invalid : ¬ c.valid) :
    ∃ before after, RejectPath c before after := by
  have startPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have choose := decided_effect c
  have live := (decision_status c.cpu).trans c.live
  obtain ⟨before, first⟩ := fragment_replay prefix_decodes startPC c.image
    ((congrArg State.status choose).trans live)
  rw [choose] at first
  have permitted := checkStraightLine_permitted prefix_decodes
  have active := first.keeps_code permitted c.image
  have rejectPC : (decided c.cpu).pc = base + BitVec.ofNat 64 180 := by rw [decision_pc, if_neg invalid]
  have returned := reject_effect c
  obtain ⟨after, last⟩ := fragment_replay reject_decodes rejectPC active returned.running
  exact ⟨before, after, first, last,
    (replay_linked (imageAt := imageAt base) (routine := Image.parser) first permitted).append
      (replay_linked (imageAt := imageAt base) (routine := Image.parser) last (checkStraightLine_permitted reject_decodes))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem scheduled_reject {base : Word} (c : Invocation base) (invalid : ¬ c.valid) (env : c.Environment) :
    ∃ out before after, RejectPath c before after ∧
      LinkedSchedule (imageAt base) env 0 c.cpu (before ++ after) out ∧
      CPUProjection (rejection c.cpu) = CPUProjection out ∧
      SameCellsOn (scope base c.cpu).protected (rejection c.cpu).mem out.mem := by
  obtain ⟨before, after, path⟩ := reject_path c invalid
  obtain ⟨out, schedule, cpu, cells⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, before, after, path, schedule, cpu, cells⟩

theorem scheduled_reject_no_output_write {base : Word} (c : Invocation base) (out : State)
    (cells : SameCellsOn (scope base c.cpu).protected (rejection c.cpu).mem out.mem) :
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p := by
  intro p inside
  exact (cells p (.inr (.inr inside))).symm.trans (reject_no_output_write c p inside)

end Crypto.BlsFpFromBytes.StandardARM64
