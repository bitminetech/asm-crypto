import Proofs.AES128GCMAD.X86Open
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128GCMAE.X86_64 (wrapperOutputCapacity)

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

private theorem enough_input {base : Val} {call : Invocation base}
    (h : ¬(call.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16))) :
    16 ≤ call.sealed.bytes.size ∧ 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat :=
  ⟨Nat.le_of_not_gt (fun short => h (.inl short)), Nat.le_of_not_gt (fun small => h (.inr small))⟩

theorem scheduled_correct {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ out events, LinkedSchedule (family base) call.authority env 0 call.cpu events out ∧
      Result call out ∧ events.length ≤ budget call ∧ ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have serial : ∃ out events, LinkedReplay (family base) call.authority call.cpu events out ∧
      Result call out ∧ events.length ≤ budget call := by
    by_cases reject : call.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)
    · obtain ⟨out, run, correct⟩ := reject_before_auth call reject
      exact ⟨out, _, run, correct, (rejected_length call).trans (by unfold budget; omega)⟩
    · obtain ⟨tag, room⟩ := enough_input reject
      obtain ⟨out, events, run, correct, bound, _⟩ := run_open call tag room
      exact ⟨out, events, run, correct, bound⟩
  obtain ⟨out, events, replay, result, time⟩ := serial
  obtain ⟨memory, actual, same⟩ := replay.scheduled env call.permissions (images_protected call) 0 call.cpu.mem (fun _ _ => rfl)
  exact ⟨_, events, actual, result.of_overlay same, time, replay.borrowed_accesses call.permissions⟩

theorem native_pair {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events outA outB,
      LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB := by
  have sameGuard : (a.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity a.cpu).toNat < 24 + (a.sealed.bytes.size - 16)) ↔
      (b.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity b.cpu).toNat < 24 + (b.sealed.bytes.size - 16)) := by
    rw [same.inputCount, same.capacity]
  by_cases reject : a.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity a.cpu).toNat < 24 + (a.sealed.bytes.size - 16)
  · obtain ⟨outA, runA, _⟩ := reject_before_auth a reject
    obtain ⟨outB, runB, _⟩ := reject_before_auth b (sameGuard.mp reject)
    rw [← rejected_public same reject] at runB
    exact ⟨_, outA, outB, runA, runB⟩
  · obtain ⟨tagA, roomA⟩ := enough_input reject
    have other : ¬(b.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity b.cpu).toNat < 24 + (b.sealed.bytes.size - 16)) := fun h =>
      reject (sameGuard.mpr h)
    obtain ⟨tagB, roomB⟩ := enough_input other
    obtain ⟨outA, _, runA, _, _, traceA⟩ := run_open a tagA roomA
    obtain ⟨outB, _, runB, _, _, traceB⟩ := run_open b tagB roomB
    rw [← traceA.same_observations same traceB tagA tagB roomA roomB] at runB
    exact ⟨_, outA, outB, runA, runB⟩

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, actual, result, bound, rights⟩ := scheduled_correct call env
    exact ⟨out, events, actual, bound, result, fun e seen a describes =>
      (List.mem_singleton.mp describes).symm ▸ rights e seen⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, runA, runB⟩ := native_pair same
    obtain ⟨_, actualA, _⟩ := runA.scheduled envA a.permissions (images_protected a) 0 a.cpu.mem (fun _ _ => rfl)
    obtain ⟨_, actualB, _⟩ := runB.scheduled envB b.permissions (images_protected b) 0 b.cpu.mem (fun _ _ => rfl)
    exact ⟨_, _, events, events.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost actual
    exact actual.1

#print axioms equal

end Crypto.AES128GCMAD.X86_64

namespace Crypto.AES128GCMAD.X86_64.aes128_gcm_ad

abbrev requirements := Crypto.AES128GCMAD.X86_64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAD.X86_64.equal

end Crypto.AES128GCMAD.X86_64.aes128_gcm_ad
