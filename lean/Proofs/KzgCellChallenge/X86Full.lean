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

def stepBound (image : Image) (args : Inputs) : Nat :=
  45 + args.commitments.size * 56 + args.entries.size * 2118 + 4 + hashSteps image args.sha.bytes.size +
    3 + Crypto.Kzg.FrFromDigest.X86_64.stepBound + 8

def Execution {image : Image} {base : Val} {c : FullInvocation image base}
    (env : c.Start) (events : List Event) (out : Cpu) : Prop :=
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

theorem run_call {image : Image} {base : Val} (c : FullInvocation image base) (env : c.Start) :
    ∃ out events, Trace c events ∧ Execution env events out ∧ events.length ≤ stepBound image c.args ∧ Result c out ∧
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
  have bound : ((head ++ shEdge) ++ sha ++ edge ++ body ++ tail).length ≤ stepBound image c.args := by
    simp only [List.length_append, countHead, hash.path.steps, countEdge, digest.native.steps, returned.count]
    have room := workspace_count workspace
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, shEdge, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call,
      workspace, built, digest, returned, rfl⟩,
    ⟨head ++ shEdge, sha, edge, body, tail, scheduled, rfl⟩, bound, result, allowed⟩

end Crypto.Kzg.CellChallenge.X86_64
