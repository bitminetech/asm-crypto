import Proofs.KzgCellChallenge.ARMSerial
import Proofs.KzgCellChallenge.ARMTranscriptTrace
import Proofs.KzgCellChallenge.ARMBound
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode)

structure Trace {image : Image} {base : Word} (c : Invocation image base)
    (events : List InstructionObservation) : Prop where
  phases : ∃ transcript hashed before head sha args digest,
    ∃ h : HashPath c transcript hashed head sha,
      BeforeReturn h before args digest ∧
        events = (((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before

theorem trace_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {xs ys : List InstructionObservation}
    (left : Trace a xs) (right : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, hA, dA, x⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, hB, dB, y⟩ := right.phases
  rw [x, y, hash_preparation_public same hA hB, hash_public same hA hB]
  obtain ⟨args, body⟩ := digest_public same dA dB
  rw [args, body, return_public same dA dB]

theorem run_call {image : Image} {base : Word} (c : Invocation image base)
    (env : BorrowEnvironment c.scope (fun _ => True)) :
    ∃ out events, Trace c events ∧ LinkedSchedule (text image base) env 0 c.cpu events out ∧
      events.length ≤ instructionBound c.args ∧ Result c out ∧
      ∀ e ∈ events, CallAccess c.scope (observedAccessEvent e) := by
  obtain ⟨transcript, hashed, head, sha, hash⟩ := run_hash_path c
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨_, path, result⟩ := finish_run returned
  obtain ⟨out, scheduled, cpu, cells⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, _, ⟨transcript, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    scheduled, whole_trace_count returned, transport_result cpu cells result, path.borrowed_accesses c.permissions⟩

abbrev Call (base : Word) := (image : Image) × Invocation image base

def SamePublicCall {base : Word} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2) b.2

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call
  Environment := fun c => BorrowEnvironment c.2.scope (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun c => c.2.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.2
  stepBound := fun c => instructionBound c.2.args
  scheduled := fun {base} c env events out => LinkedSchedule (text c.1 base) env 0 c.2.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (text c.1 base) env 0 c.2.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublicCall

namespace kzg_cell_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, _, ran, bound, result, allowed⟩ := run_call c.2 env
    exact ⟨out, events, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base c d envC envD same profile
    obtain ⟨imageC, c⟩ := c
    obtain ⟨imageD, d⟩ := d
    obtain ⟨sameImage, publicRegisters⟩ := same
    change imageC = imageD at sameImage
    subst imageD
    obtain ⟨outC, eventsC, left, runC, _, _, _⟩ := run_call c envC
    obtain ⟨outD, eventsD, right, runD, _, _, _⟩ := run_call d envD
    have sameEvents := trace_public publicRegisters left right
    rw [← sameEvents] at runD
    exact ⟨outC, outD, _, _, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩

#print axioms equal

end kzg_cell_challenge
end Crypto.Kzg.CellChallenge.ARM64
