import Proofs.BlsG2Uncompress.ARMAmbientResult

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Linked (LinkedSchedule)

def AmbientInvocation.Environment {base : Address} (c : AmbientInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem ambient_pair {base : Address} (a b : AmbientInvocation base)
    (envA : a.Environment) (envB : b.Environment) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ pairedBound ∧
      LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧
      LinkedSchedule (imageAt base) envB 0 b.cpu events outB ∧
      AmbientResult a outA ∧ AmbientResult b outB ∧
      (∀ e ∈ events, CallAccess (scope base a.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scope base b.cpu) (observedAccessEvent e)) := by
  obtain ⟨sa, sb, fa, fb, events, bound, fullA, fullB, smallA, smallB, seenA, seenB,
    resultA, resultB, ownedA, ownedB, frameA, frameB⟩ := ambient_pair_paths a b same
  obtain ⟨outA, runA, checkedA⟩ := ambient_realize a envA smallA fullA seenA resultA ownedA frameA
  obtain ⟨outB, runB, checkedB⟩ := ambient_realize b envB smallB fullB seenB resultB ownedB frameB
  exact ⟨outA, outB, events, bound, runA, runB, checkedA, checkedB, ownedA, ownedB⟩

#print axioms ambient_pair

def ambientSpecification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := AmbientResult
  stepBound := fun _ => pairedBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace ambient

def requirements : Stateless.Requirements := ambientSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine ambientSpecification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨out, _, events, bound, run, _, result, _, access, _⟩ :=
      ambient_pair c c env env ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨out, events, run, bound, result,
      fun event hit accessArg member => (List.mem_singleton.mp member).symm ▸ access event hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, _, runA, runB, _, _, _, _⟩ := ambient_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal
end ambient
end Crypto.BlsG2Uncompress.ARM64
