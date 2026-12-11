import Proofs.Ed25519FePow.ARM64FreshPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_scoped restore_linked_path)

private theorem restrict_public {base : Word} {c d : Call base} (same : SamePublic c d) :
    SamePublic c.restrict d.restrict := by
  refine ⟨same.stack, same.source, same.expAddress, ?_, same.destination, same.link⟩
  change fieldAt (Crypto.BlsFp12Mul.ARM64.view _ c.cpu) (exponentArea c.cpu).base =
    fieldAt (Crypto.BlsFp12Mul.ARM64.view _ d.cpu) (exponentArea d.cpu).base
  simpa only [fieldAt, Crypto.X25519.Add.ARM64.readWords, view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] using same.expBytes

private theorem schedule_trace {base : Word} {c : Call base} (env : c.Environment)
    {seen : List InstructionObservation} {out : State}
    (trace : LinkedExecution (imageAt base) c.restrict.cpu seen out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu seen actual := by
  have owned := trace.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨serial, native, _, _⟩ := restore_linked_path trace c.cpu rfl
  obtain ⟨actual, walk, _, _⟩ := schedule_owned native env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, walk⟩

private theorem scheduled_public {base : Word} {c d : Call base} (same : SamePublic c d)
    (envS : c.Environment) (envT : d.Environment) :
    ∃ outS outT seen, LinkedSchedule (imageAt base) envS 0 c.cpu seen outS ∧
      LinkedSchedule (imageAt base) envT 0 d.cpu seen outT := by
  obtain ⟨seen, first, second⟩ := whole_public (restrict_public same)
  obtain ⟨outS, a⟩ := schedule_trace envS first
  obtain ⟨outT, b⟩ := schedule_trace envT second
  exact ⟨outS, outT, seen, a, b⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := ScheduledResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := ambient_result c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envS envT same profile
    obtain ⟨outS, outT, events, runS, runT⟩ := scheduled_public same envS envT
    exact ⟨outS, outT, events, (events.map profile).sum, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end ed25519_fe_pow

end Crypto.Ed25519.FePow.ARM64
