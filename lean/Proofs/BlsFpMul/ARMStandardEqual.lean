import Proofs.BlsFpMul.ARMStandardTransport
namespace Crypto.BlsFpMul.ARM64.StandardCall

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

private theorem scheduledMul {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (StandardPublic.program base) c.cpu stagedCode events (run c.cpu) ∧
      ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out ∧
      events.length ≤ 456 ∧ MulResult c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨result, facts⟩ := serialFacts c
  obtain ⟨events, walk⟩ := pathOfRun c facts.running
  obtain ⟨out, schedule, states, cells⟩ := walk.scheduled allowedCode env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, walk, schedule, by rw [walk.event_count, stepCount], transport c facts states cells,
    walk.borrowed_accesses allowedCode c.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => mulScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := MulResult
  stepBound := fun _ => 456
  scheduled := fun {base} c env events out => ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters (StandardTrace.publicArgs .entry) a.cpu b.cpu

namespace bls_fp_mul_standard

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 12000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have observed := StandardPublic.public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end bls_fp_mul_standard
end Crypto.BlsFpMul.ARM64.StandardCall
