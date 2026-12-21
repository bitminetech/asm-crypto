import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeSerial
open private extend from Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect
set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (word_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess ScheduledExecution)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.HMACSHA256.X86_64 (authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {outer : BorrowScope}


theorem serialBody {image : Image} {base : Val} (c : FullInvocation image base) :
    ∃ out events, Trace c events ∧ SerialCall c events out ∧ events.length ≤ stepBound image c.args ∧
      Result c out ∧ (∀ p, ¬c.toInvocation.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) := by
  obtain ⟨ready, head, preparation, built, workspace⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, shEdge, sha, hash⟩ := linked_hash built preparation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish preparation digest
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
  refine ⟨serial,_,⟨head, shEdge, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call,
      workspace, built, digest, returned, rfl⟩,
    ⟨head,ready,shEdge,inner,sha,hashed,edge,body,before,tail,preparation,hash,call,digest,returned,rfl⟩,
    bound,returned.result,?_⟩
  intro p away
  have noStack : ¬(frame c.cpu).Contains p := fun k => away ⟨_,by simp [exclusive],k⟩
  have prior := digest.frame p (fun k => away ⟨_,by simp [exclusive],k⟩)
    (fun k => noStack (nested_inside c.toInvocation p k))
    (fun k => away ⟨_,by simp [exclusive,resultRegion],k⟩)
  exact (returned.path.keeps_unwritable p (fun w => away (c.grants.write p w))).trans
    (prior.trans (framed_safe c.toInvocation p noStack))

theorem Guard.Enough.serial {image : Image} {base : Val} (c : Guard.Enough image base) :
    ∃ out tail, Trace c.body tail ∧ SerialCall c.body tail out ∧
      (c.head ++ tail).length ≤ 13 + stepBound image c.args ∧ c.Result out ∧
      (∀ p, ¬c.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) := by
  obtain ⟨out,tail,trace,exec,bound,result,keeps⟩ := serialBody c.body
  refine ⟨out,tail,trace,exec,?_,Guard.Enough.result result,?_⟩
  · rw [List.length_append,c.prefix.2]
    exact Nat.add_le_add_left bound _
  · intro p away
    exact (keeps p away).trans (congrArg (fun m : Mem => m.read p) c.ready.memory)

#print axioms serialBody
#print axioms Guard.Enough.serial
end Crypto.Kzg.CellChallenge.X86_64
