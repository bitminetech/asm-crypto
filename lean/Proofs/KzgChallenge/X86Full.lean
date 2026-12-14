import Proofs.KzgChallenge.X86Observation
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.X86_64 (Event)

theorem event_count (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents, List.length_cons, ih]

def stepBound : Nat := 131165 + Crypto.X86_64.callSteps 131152 + Crypto.Kzg.FrFromDigest.X86_64.stepBound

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
  have countHead : head.length = 131153 := by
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

#print axioms run_call

end Crypto.Kzg.Challenge.X86_64
