import Proofs.AES128GCMAE.RISCVAcceptedResult
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Reference (gcmRequired)

def specification : BorrowedNative where
  State := Machine × CPU
  Event := List Access
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {_} call => call.scope
  accesses group := group.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.allowed
  result := fun {_} call out => Result call out.2 out.1
  stepBound := fun {_} call => budget call
  scheduled := fun {_} call env events out =>
    SailPath env.schedule 0 call.machine call.cpu events out.1 out.2
  costed := fun {_} call env _ events out cost =>
    SailPath env.schedule 0 call.machine call.cpu events out.1 out.2 ∧ cost = events.length
  samePublic := fun {_} a b => SamePublic a b

theorem scheduled_correct {base : Addr} (call : Invocation base) (env : Environment call) :
    ∃ (events : List (List Access)) (out : CPU) (final : Machine),
      SailPath env.schedule 0 call.machine call.cpu events final out ∧ Result call out final ∧
      events.length ≤ budget call ∧
      ∀ group ∈ events, ∀ access ∈ group, CallAccess call.scope (memoryEvent access) := by
  by_cases short : (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext
  · obtain ⟨out, final, actual, correct, bound, rights⟩ := reject_correct call env short
    exact ⟨_, out, final, actual, correct, bound.trans (Nat.le_max_left _ _), rights⟩
  · obtain ⟨events, out, final, actual, correct, bound, rights, _⟩ :=
      accept_correct call env (Nat.le_of_not_gt short)
    exact ⟨events, out, final, actual, correct, bound, rights⟩

theorem scheduled_pair {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (envA : Environment a) (envB : Environment b) :
    ∃ (events : List (List Access)) (outA outB : CPU) (finalA finalB : Machine),
      SailPath envA.schedule 0 a.machine a.cpu events finalA outA ∧
      SailPath envB.schedule 0 b.machine b.cpu events finalB outB := by
  have required : gcmRequired a.plaintext = gcmRequired b.plaintext := by
    unfold gcmRequired
    rw [same.inputCount]
  by_cases shortA : (wrapperOutputCapacity a.cpu).toNat < gcmRequired a.plaintext
  · have shortB : (wrapperOutputCapacity b.cpu).toNat < gcmRequired b.plaintext :=
      same.capacity ▸ required ▸ shortA
    obtain ⟨outA, finalA, actualA, _, _, _⟩ := reject_correct a envA shortA
    obtain ⟨outB, finalB, actualB, _, _, _⟩ := reject_correct b envB shortB
    rw [← rejection_public a b same shortA shortB] at actualB
    exact ⟨_, outA, outB, finalA, finalB, actualA, actualB⟩
  · have roomA := Nat.le_of_not_gt shortA
    have roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat :=
      same.capacity ▸ required ▸ roomA
    obtain ⟨events, outA, finalA, actualA, _, _, _, traceA⟩ := accept_correct a envA roomA
    obtain ⟨_, outB, finalB, actualB, _, _, _, traceB⟩ := accept_correct b envB roomB
    rw [← accepted_public same traceA traceB roomA roomB] at actualB
    exact ⟨events, outA, outB, finalA, finalB, actualA, actualB⟩

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, out, final, actual, correct, bound, rights⟩ := scheduled_correct call env
    refine ⟨⟨final, out⟩, events, actual, bound, correct, ?_⟩
    intro group covered access hit
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp hit
    exact rights group covered entry inside
  · intro base a b envA envB same _
    obtain ⟨events, outA, outB, finalA, finalB, left, right⟩ := scheduled_pair same envA envB
    exact ⟨⟨finalA, outA⟩, ⟨finalB, outB⟩, events, events.length, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
  · intro base call env profile events out cost ran
    exact ran.1

#print axioms equal
end Crypto.AES128GCMAE.RISCV64
