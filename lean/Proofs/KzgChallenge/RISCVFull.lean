import Proofs.KzgChallenge.RISCVObservation
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access callSteps memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (Op observations)

def stepBound : Nat := 98411 + callSteps 131152 + Crypto.Kzg.FrFromDigest.RISCV64.stepBound

def Execution {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ head sha edge early body late tail, Scheduled env head sha edge early body late tail out ∧
    events = head ++ sha ++ edge ++ early ++ body ++ late ++ tail

structure Trace {image : Image} {base : Addr} (c : FullInvocation image base) (events : List (List Access)) : Prop where
  phases : ∃ head sha edge early body late tail w inner hashed entry mid middle before out headOps edgeOps,
    ∃ h : HashPath c.toInvocation w headOps head sha inner hashed,
    ∃ child : Digest.ChildInvocation (digestBase image base),
      DigestPath c h child edgeOps edge early body late entry mid middle before ∧ Finish c before out tail ∧
        events = head ++ sha ++ edge ++ early ++ body ++ late ++ tail

theorem trace_public {image : Image} {base : Addr} {a b : FullInvocation image base} (same : SamePublic a b)
    {l r : List (List Access)} (left : Trace a l) (right : Trace b r) : l = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, d, f, rfl⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', _, d', f', rfl⟩ := right.phases
  exact same_observations same h h' d d' f f'

private theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp only [observations, List.length_cons, ih]

theorem run_call {image : Image} {base : Addr} (c : FullInvocation image base) (env : c.Environment) :
    ∃ out events, Trace c events ∧ Execution env events out ∧ events.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope image base c.cpu) (memoryEvent a) := by
  obtain ⟨w, headOps, head, sha, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨child, edgeOps, edge, early, body, late, entry, mid, middle, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, finished⟩ := finish digest
  obtain ⟨actual, executed, result, allowed⟩ := compose_schedule env hash digest finished
  have edgeCount : edge.length = 5 := by
    rw [digest.shape, List.length_append, observations_count, (exact_callee_args image).2]
    rfl
  have shaCount := hash.length
  rw [message_size] at shaCount
  have childCount : (early ++ body ++ late).length = Crypto.Kzg.FrFromDigest.RISCV64.stepBound := by
    simp only [List.length_append, digest.digest.wrapper.event_count, digest.digest.multiply.event_count,
      digest.digest.returnPath.event_count, Crypto.Kzg.FrFromDigest.RISCV64.stepBound]
  have size : (head ++ sha ++ edge ++ early ++ body ++ late ++ tail).length ≤ stepBound := by
    simp only [List.length_append] at childCount ⊢
    rw [hash.count, shaCount, edgeCount, finished.count]
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, sha, edge, early, body, late, tail, w, inner, hashed, entry, mid, middle, before, serial,
      headOps, edgeOps, hash, child, digest, finished, rfl⟩,
    ⟨head, sha, edge, early, body, late, tail, executed, rfl⟩, size, result, allowed⟩

#print axioms run_call

end Crypto.Kzg.Challenge.RISCV64
