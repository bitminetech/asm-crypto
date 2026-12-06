import Proofs.KzgChallenge.RISCVObservation
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access callSteps memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (Op observations)

def stepBound : Nat := 98406 + callSteps 131152 + Crypto.Kzg.FrFromDigest.RISCV64.stepBound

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

abbrev Call (base : Addr) := (image : Image) × FullInvocation image base

def SamePublicCall {base : Addr} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2) b.2

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call
  Environment := fun c => c.2.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope c.1 base c.2.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick state := env.event tick state.1
  permittedEnvironment env tick state := env.permitted tick state.1
  result := fun c out => Result c.2 out.1
  stepBound := fun _ => stepBound
  scheduled := fun _ env events out => Execution env events out
  costed := fun _ env profile events out cost => Execution env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublicCall

namespace kzg_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, _, ran, bound, result, allowed⟩ := run_call c.2 env
    refine ⟨out, events, ran, bound, result, ?_⟩
    intro e hit access member
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    exact allowed _ hit _ ha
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
end Crypto.Kzg.Challenge.RISCV64
