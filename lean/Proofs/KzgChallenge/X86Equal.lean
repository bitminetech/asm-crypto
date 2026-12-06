import Proofs.KzgChallenge.X86Observation
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.X86_64 (Event)

private theorem event_count (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents, List.length_cons, ih]

def stepBound : Nat := 131162 + Crypto.X86_64.callSteps 131152 + Crypto.Kzg.FrFromDigest.X86_64.stepBound

def Execution {image : Image} {base : Val} {c : FullInvocation image base}
    (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ∃ head sha edge body tail, Scheduled env head sha edge body tail out ∧ events = head ++ sha ++ edge ++ body ++ tail

structure Trace {image : Image} {base : Val} (c : FullInvocation image base) (events : List Event) : Prop where
  paths : ∃ head sha edge body tail ready inner hashed before out,
    ∃ h : HashPath c.toInvocation head sha ready inner hashed,
    ∃ call : Digest.ChildInvocation (callTarget image base false),
      DigestPath c h call edge body before ∧ Finish c before out tail ∧
        events = head ++ sha ++ edge ++ body ++ tail

theorem trace_public {image : Image} {base : Val} {a b : FullInvocation image base} (same : SamePublic a b)
    {l r : List Event} (left : Trace a l) (right : Trace b r) : l = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _, d, f, rfl⟩ := left.paths
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h', _, d', f', rfl⟩ := right.paths
  exact same_observations same h h' d d' f f'

theorem run_call {image : Image} {base : Val} (c : FullInvocation image base) (env : c.Environment) :
    ∃ out events, Trace c events ∧ Execution env events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope image base c.cpu) (eventAccess e) := by
  obtain ⟨head, sha, ready, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish digest
  obtain ⟨actual, scheduled, result, allowed⟩ := compose_schedule env hash digest returned
  have countHead : head.length = 131151 := by
    obtain ⟨_, work, shape⟩ := hash.shape
    rw [shape]
    simp only [List.length_append, work.length, event_count]
    rfl
  have countEdge : edge.length = 3 := by
    rw [digest.shape]
    simp only [List.length_append, event_count]
    rfl
  have hashCount := hash.hashRun.steps
  rw [message_size] at hashCount
  have bound : (head ++ sha ++ edge ++ body ++ tail).length ≤ stepBound := by
    simp only [List.length_append, countHead, hashCount, countEdge, digest.native.steps, returned.count]
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call, digest,
    returned, rfl⟩, ⟨head, sha, edge, body, tail, scheduled, rfl⟩, bound, result, allowed⟩

abbrev Call (base : Val) := (image : Image) × FullInvocation image base

def SamePublicCall {base : Val} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2) b.2

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call
  Environment := fun c => c.2.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope c.1 base c.2.cpu
  accesses e := [eventAccess e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.2
  stepBound := fun _ => stepBound
  scheduled := fun _ env events out => Execution env events out
  costed := fun _ env _ events out cost => Execution env events out ∧ cost = events.length
  samePublic := SamePublicCall

namespace kzg_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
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

end kzg_challenge
end Crypto.Kzg.Challenge.X86_64
