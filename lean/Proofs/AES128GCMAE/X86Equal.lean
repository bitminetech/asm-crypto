import Proofs.AES128GCMAE.X86AcceptedReturn
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def Invocation.Environment {base : Val} (call : Invocation base) := Crypto.X86_64.Environment call.scope

theorem Result.of_overlay {base : Val} {call : Invocation base} {s : Cpu} {mem : Mem}
    (result : Result call s) (same : KeepsBorrowed call.scope s.mem.read mem.read) :
    Result call {s with mem := mem} := by
  refine ⟨result.returns, result.stack, result.live, result.saved, result.platform, result.status, ?_, ?_⟩
  · intro value correct
    obtain ⟨wellFormed, fits, encoded⟩ := result.output value correct
    refine ⟨wellFormed, fits, encoded.preserved wellFormed fits call.outputAccess.valid ?_⟩
    intro p owned
    have sameByte := same p (.inr (.inr owned))
    change some ((none : Option Arm64.Perm), mem.read p) = some (none, s.mem.read p)
    rw [sameByte]
  · intro p owned stack output
    exact (same p owned).trans (result.frame p owned stack output)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_} call => call.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun {_} call out => Result call out
  stepBound := fun {_} call => budget call
  scheduled := fun {base} call env events out => LinkedSchedule (family base) call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (family base) call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun {_} a b => SamePublic a b

open Crypto.Reference (gcmRequired)

theorem scheduled_correct {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ out events, LinkedSchedule (family base) call.authority env 0 call.cpu events out ∧
      Result call out ∧ events.length ≤ budget call ∧ ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have serial : ∃ out events, LinkedReplay (family base) call.authority call.cpu events out ∧
      Result call out ∧ events.length ≤ budget call := by
    by_cases small : (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext
    · obtain ⟨run, correct, time⟩ := reject_serial call small
      exact ⟨_, _, run, correct, time.trans (by unfold budget bodyBudget; omega)⟩
    · obtain ⟨out, events, run, correct, time, _⟩ := accepted_native call (Nat.le_of_not_gt small)
      exact ⟨out, events, run, correct, time⟩
  obtain ⟨out, events, replay, result, time⟩ := serial
  obtain ⟨memory, actual, same⟩ := replay.scheduled env call.permissions (images_protected call) 0 call.cpu.mem (fun _ _ => rfl)
  exact ⟨_, events, actual, result.of_overlay same, time, replay.borrowed_accesses call.permissions⟩

theorem accepted_scheduled_pair {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (envA : a.Environment) (envB : b.Environment)
    (room : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat) :
    ∃ outA outB events,
      LinkedSchedule (family base) a.authority envA 0 a.cpu events outA ∧
      LinkedSchedule (family base) b.authority envB 0 b.cpu events outB := by
  have other : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat := by
    unfold gcmRequired at room ⊢
    rwa [← same.capacity, ← same.inputCount]
  obtain ⟨_, left, runA, _, _, traceA⟩ := accepted_native a room
  obtain ⟨_, right, runB, _, _, traceB⟩ := accepted_native b other
  obtain ⟨_, actualA, _⟩ := runA.scheduled envA a.permissions (images_protected a) 0 a.cpu.mem (fun _ _ => rfl)
  obtain ⟨_, actualB, _⟩ := runB.scheduled envB b.permissions (images_protected b) 0 b.cpu.mem (fun _ _ => rfl)
  rw [← traceA.same_observations same traceB room other] at actualB
  exact ⟨_, _, left, actualA, actualB⟩

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, actual, result, time, rights⟩ := scheduled_correct call env
    exact ⟨out, events, actual, time, result, fun e seen a describes =>
      (List.mem_singleton.mp describes).symm ▸ rights e seen⟩
  · intro base a b envA envB same _
    have paired : ∃ (outA outB : Cpu) (events : List Event),
        LinkedSchedule (family base) a.authority envA 0 a.cpu events outA ∧
        LinkedSchedule (family base) b.authority envB 0 b.cpu events outB := by
      by_cases small : (wrapperOutputCapacity a.cpu).toNat < gcmRequired a.plaintext
      · obtain ⟨outA, outB, left, right⟩ := rejection_scheduled_pair same envA envB small
        exact ⟨outA, outB, _, left, right⟩
      · exact accepted_scheduled_pair same envA envB (Nat.le_of_not_gt small)
    obtain ⟨outA, outB, events, left, right⟩ := paired
    exact ⟨outA, outB, events, events.length, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
  · intro base call env profile events out cost actual
    exact actual.1

#print axioms equal
end Crypto.AES128GCMAE.X86_64
