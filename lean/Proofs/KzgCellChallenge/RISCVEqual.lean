import Proofs.KzgCellChallenge.RISCVObservation
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Addr callSteps memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (Replay Op)

def instructionBound (args : Inputs) : Nat :=
  (transcriptOps args.commitments.size args.entries.size).length + 3 + callSteps args.sha.bytes.size +
    3 + Crypto.Kzg.FrFromDigest.RISCV64.stepBound + returnOps.length

def Execution {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ (inner : CPU) (head sha edge start body finish tail : List (List Access)),
    Scheduled env head sha edge start body finish tail inner out ∧
      events = head ++ sha ++ edge ++ start ++ body ++ finish ++ tail

structure Trace {image : Image} {base : Addr} (c : FullInvocation image base) (events : List (List Access)) : Prop where
  phases : ∃ (s inner hashed entry mid product before out : CPU)
      (head shaEdge sha edge start body tail leave : List (List Access)),
    Replay image.chunks base c.cpu (transcriptOps c.args.commitments.size c.args.entries.size) head s ∧
    TranscriptReady c.toInvocation s ∧ NativeHashLinked c.toInvocation s inner hashed shaEdge sha ∧
    NativeDigestLinked c hashed entry mid product before edge start body tail ∧
    Replay image.chunks base before returnOps leave out ∧
    events = (head ++ shaEdge) ++ sha ++ edge ++ start ++ body ++ tail ++ leave

theorem trace_public {image : Image} {base : Addr} {a b : FullInvocation image base}
    (same : SamePublic a.toInvocation b.toInvocation) {l r : List (List Access)}
    (left : Trace a l) (right : Trace b r) : l = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pa, ra, ha, da, fa, rfl⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pb, rb, hb, db, fb, rfl⟩ := right.phases
  exact whole_public same pa pb ra rb ha hb da db fa fb

theorem run_call {image : Image} {base : Addr} (c : FullInvocation image base) (env : c.Environment) :
    ∃ out events, Trace c events ∧ Execution env events out ∧
      events.length ≤ instructionBound c.args ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess c.toInvocation.scope (memoryEvent a) := by
  obtain ⟨workspace, head, path, built⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, edgeSHA, sha, hash⟩ := linked_hash built path
  obtain ⟨entry, mid, product, before, edge, start, body, tail, digest⟩ := linked_digest c built hash path
  obtain ⟨out, returned, epilogue, done⟩ := finish built hash digest path
  obtain ⟨actual, scheduled, result, footprint⟩ := compose_schedule env path hash digest epilogue done
  obtain ⟨child, projection, native⟩ := digest.child
  have childCount : (start ++ body ++ tail).length = Crypto.Kzg.FrFromDigest.RISCV64.stepBound := by
    simp only [List.length_append, native.wrapper.event_count, native.multiply.event_count, native.returnPath.event_count,
      Crypto.Kzg.FrFromDigest.RISCV64.stepBound]
  have shape (sha : Bool) : (callArgs sha ++ [callOp image sha]).length = 3 := by cases sha <;> rfl
  have bound : ((head ++ edgeSHA) ++ sha ++ edge ++ start ++ body ++ tail ++ returned).length ≤
      instructionBound c.args := by
    simp only [List.length_append] at childCount ⊢
    rw [path.event_count, hash.wrapper.event_count, shape, hash.length, digest.edgePath.event_count, shape,
      epilogue.event_count]
    unfold instructionBound
    omega
  exact ⟨actual, _, ⟨workspace, inner, hashed, entry, mid, product, before, out, head, edgeSHA, sha, edge,
    start, body, tail, returned, path, built, hash, digest, epilogue, rfl⟩,
    ⟨inner, _, sha, edge, start, body, tail, returned, scheduled, rfl⟩, bound, result, footprint⟩

abbrev Call (base : Addr) := (image : Image) × FullInvocation image base

def SamePublicCall {base : Addr} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2.toInvocation) b.2.toInvocation

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call
  Environment := fun c => c.2.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => c.2.toInvocation.scope
  accesses e := e.map memoryEvent
  environmentAccess env tick state := env.event tick state.1
  permittedEnvironment env tick state := env.permitted tick state.1
  result := fun c out => Result c.2 out.1
  stepBound := fun c => instructionBound c.2.args
  scheduled := fun _ env events out => Execution env events out
  costed := fun _ env profile events out cost => Execution env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublicCall

namespace kzg_cell_challenge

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

end kzg_cell_challenge
end Crypto.Kzg.CellChallenge.RISCV64
