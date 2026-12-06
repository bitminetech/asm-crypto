import Proofs.KzgCellChallenge.X86Observation
import Proofs.KzgCellChallenge.X86Bounds
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.X86_64 (Event)

private theorem event_count (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents, List.length_cons, ih]

def stepBound (args : Inputs) : Nat :=
  45 + args.commitments.size * 56 + args.entries.size * 2118 + 4 + Crypto.X86_64.callSteps args.sha.bytes.size +
    3 + Crypto.Kzg.FrFromDigest.X86_64.stepBound + 8

def Execution {image : Image} {base : Val} {c : FullInvocation image base}
    (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ∃ head sha edge body tail, Scheduled env head sha edge body tail out ∧ events = head ++ sha ++ edge ++ body ++ tail

structure Trace {image : Image} {base : Val} (c : FullInvocation image base) (events : List Event) : Prop where
  paths : ∃ (head shEdge sha edge body tail : List Event) (ready inner hashed before out : Cpu),
    ∃ h : NativeHashLinked c.toInvocation ready inner hashed shEdge sha,
    ∃ call : Digest.ChildInvocation (callTarget image base false),
      WorkspaceTrace c.toInvocation head ∧ TranscriptReady c.toInvocation ready ∧
      DigestPath c h call edge body before ∧ Finish c before out tail ∧
        events = (head ++ shEdge) ++ sha ++ edge ++ body ++ tail

theorem trace_public {image : Image} {base : Val} {a b : FullInvocation image base}
    (same : SamePublic a.toInvocation b.toInvocation)
    {l r : List Event} (left : Trace a l) (right : Trace b r) : l = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _, wa, ra, d, f, rfl⟩ := left.paths
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h', _, wb, rb, d', f', rfl⟩ := right.paths
  exact whole_public same wa wb ra rb h h' d d' f f'

theorem run_call {image : Image} {base : Val} (c : FullInvocation image base) (env : c.Environment) :
    ∃ out events, Trace c events ∧ Execution env events out ∧ events.length ≤ stepBound c.args ∧ Result c out ∧
      ∀ e ∈ events, CallAccess c.toInvocation.scope (eventAccess e) := by
  obtain ⟨ready, head, preparation, built, workspace⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, shEdge, sha, hash⟩ := linked_hash built preparation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish preparation digest
  obtain ⟨actual, scheduled, result, allowed⟩ := compose_schedule env preparation hash digest returned
  have countHead : shEdge.length = 4 := by
    rw [hash.shape]
    simp only [List.length_append, events_count]
    rfl
  have countEdge : edge.length = 3 := by
    rw [digest.shape]
    simp only [List.length_append, events_count]
    rfl
  have bound : ((head ++ shEdge) ++ sha ++ edge ++ body ++ tail).length ≤ stepBound c.args := by
    simp only [List.length_append, countHead, hash.path.steps, countEdge, digest.native.steps, returned.count]
    have room := workspace_count workspace
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, shEdge, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call,
      workspace, built, digest, returned, rfl⟩,
    ⟨head ++ shEdge, sha, edge, body, tail, scheduled, rfl⟩, bound, result, allowed⟩

abbrev Call (base : Val) := (image : Image) × FullInvocation image base

def SamePublicCall {base : Val} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2.toInvocation) b.2.toInvocation

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call
  Environment := fun c => c.2.Environment
  Profile := fun _ => Unit
  scope := fun c => c.2.toInvocation.scope
  accesses e := [eventAccess e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.2
  stepBound := fun c => stepBound c.2.args
  scheduled := fun _ env events out => Execution env events out
  costed := fun _ env _ events out cost => Execution env events out ∧ cost = events.length
  samePublic := SamePublicCall

namespace kzg_cell_challenge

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

end kzg_cell_challenge
end Crypto.Kzg.CellChallenge.X86_64
