import Proofs.KzgChallenge.RISCVFull
import Proofs.KzgVerifyBlobKzgProof.Annotate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access callSteps memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (Op observations)


open Crypto.HMACSHA256 (regionSlice_inside)

open Crypto.BlsHashToG2Point (Retained)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.RISCV64 (restoredFrame_memory)

theorem Finish.memory {image : Image} {base : Addr} {c : FullInvocation image base}
    {s out : CPU} {trace} (run : Finish c s out trace) : out.mem = s.mem := by
  rw [run.path.execution,finishOps,Crypto.Poly1305.RISCV64.execute_append,skip_short,Qualified.restore_execution]
  exact restoredFrame_memory .key (s.advance 4)


structure BlobRun {image : Image} {base : Addr} (c : FullInvocation image base)
    (out : CPU) (events : List (List Access)) : Prop where
  path : ∃ head sha edge early body late tail w inner hashed entry mid middle before headOps edgeOps,
    ∃ h : HashPath c.toInvocation w headOps head sha inner hashed,
    ∃ child : Digest.ChildInvocation (digestBase image base),
      DigestPath c h child edgeOps edge early body late entry mid middle before ∧ Finish c before out tail ∧
        events = head ++ sha ++ edge ++ early ++ body ++ late ++ tail
  result : Result c out
  bound : events.length ≤ stepBound
  frame : ∀ p, ¬(scope image base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : Retained c.cpu.mem out.mem

theorem BlobRun.trace {image : Image} {base : Addr} {c : FullInvocation image base}
    {out : CPU} {events : List (List Access)} (run : BlobRun c out events) : Trace c events := by

  obtain ⟨a,b,d,e,f,g,j,k,l,m,n,o,p,q,r,t,u,w,x,y,z⟩ := run.path
  exact ⟨a,b,d,e,f,g,j,k,l,m,n,o,p,q,out,r,t,u,w,x,y,z⟩

open private observations_count from Proofs.KzgChallenge.RISCVFull

theorem FullInvocation.blob_run {image : Image} {base : Addr} (c : FullInvocation image base) :
    ∃ out events, BlobRun c out events := by
  obtain ⟨w, headOps, head, sha, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨child, edgeOps, edge, early, body, late, entry, mid, middle, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, finished⟩ := finish digest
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

  refine ⟨serial,_,⟨head,sha,edge,early,body,late,tail,w,inner,hashed,entry,mid,middle,before,
    headOps,edgeOps,hash,child,digest,finished,rfl⟩,finished.result,size,?_,?_⟩
  · intro p outside
    rw [finished.memory]
    have sm : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have sv := c.valid _ (List.mem_append_right _ sm)
    have noStack : ¬(ownedStack c.cpu).Contains p := fun h => outside ⟨_,sm,h⟩
    exact (digest.frame p (fun h => outside ⟨_,by simp [exclusiveRegions],h⟩)
      (fun h => noStack (regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p h))
      (fun h => outside ⟨_,by simp [exclusiveRegions],h⟩)).trans (saved_frame_outside c.toInvocation p noStack)
  · rw [finished.memory]
    refine ⟨funext fun p => ?_,fun p k read => ?_⟩
    · exact (replay_permissions digest.digest.returnPath p).trans ((replay_permissions digest.digest.multiply p).trans
        ((replay_permissions digest.digest.wrapper p).trans ((replay_permissions digest.edgePath p).trans
        ((hash.serial.perm p).trans (replay_permissions hash.wrapper p)))))
    · exact replay_readable digest.digest.returnPath p k
        (replay_readable digest.digest.multiply p k (replay_readable digest.digest.wrapper p k
          (replay_readable digest.edgePath p k ((hash.serial.permissions p k).2 (replay_readable hash.wrapper p k read)))))

#print axioms Finish.memory
#print axioms BlobRun.trace
#print axioms FullInvocation.blob_run

end Crypto.Kzg.Challenge.RISCV64
