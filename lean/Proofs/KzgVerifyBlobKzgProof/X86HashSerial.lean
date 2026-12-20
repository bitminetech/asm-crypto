import Proofs.KzgChallenge.X86Full
import Proofs.KzgVerifyBlobKzgProof.Annotate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.X86_64 (Event)


open Crypto.HMACSHA256 (regionSlice_inside)

open private nested_slice from Proofs.KzgChallenge.X86Return
open private joined_bound from Proofs.KzgChallenge.X86Full

structure BlobRun {image : Image} {base : Val} (c : FullInvocation image base)
    (out : Cpu) (events : List Event) : Prop where
  path : ∃ head sha edge body tail ready inner hashed before,
    ∃ h : HashPath c.toInvocation head sha ready inner hashed,
    ∃ call : Digest.ChildInvocation (callTarget image base false),
      DigestPath c h call edge body before ∧ Finish c before out tail ∧
        events = head ++ sha ++ edge ++ body ++ tail
  result : Result c out
  bound : events.length ≤ stepBound
  frame : ∀ p, ¬(scope image base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

theorem BlobRun.trace {image : Image} {base : Val} {c : FullInvocation image base}
    {out : Cpu} {events : List Event} (run : BlobRun c out events) : Trace c events := by

  obtain ⟨a,b,d,e,f,g,j,k,l,m,n,o,p,q⟩ := run.path
  exact ⟨a,b,d,e,f,g,j,k,l,out,m,n,o,p,q⟩

theorem FullInvocation.blob_run {image : Image} {base : Val} (c : FullInvocation image base) :
    ∃ out events, BlobRun c out events := by
  obtain ⟨head, sha, ready, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish digest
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
  have costs : hashSteps image ≤ max hardwareSteps (Crypto.X86_64.callSteps 131152) := by
    unfold hashSteps
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have bound : (head ++ sha ++ edge ++ body ++ tail).length ≤ stepBound := by
    simp only [List.length_append, countHead, hashCount, countEdge, digest.native.steps, returned.count]
    exact joined_bound _ _ _ costs

  refine ⟨serial,_,⟨head,sha,edge,body,tail,ready,inner,hashed,before,hash,call,digest,returned,rfl⟩,
    returned.result,bound,?_⟩
  intro p away
  have noStack : ¬(ownedStack c.cpu).Contains p := fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩
  have valid := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
  have before := digest.frame p (fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩)
    (fun inside => noStack (regionSlice_inside _ _ _ valid (by change _ ≤ 568;decide) p
      (nested_slice c.cpu ▸ inside))) (fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩)
  exact (returned.path.keeps_unwritable p (fun w => away (c.grants.write p w))).trans
      (before.trans (framed_frame c.toInvocation p noStack))

#print axioms BlobRun.trace
#print axioms FullInvocation.blob_run

end Crypto.Kzg.Challenge.X86_64
