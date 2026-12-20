import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReductionSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Transcript (Message digest randomSlot request Randomized)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.FrFromDigest (digestAt)


variable {ctx : Context} {s t u z : CPU} {v : Input} {r : Region} {n : Nat}
  {a : Batch} {l k : Log}

theorem Site.same (h : Site ctx r n s) (g : Site ctx r n t)
    (stack : s.reg 2 = t.reg 2)
    (left : Run h.call l u) (right : Run g.call k z) : l = k := by
  obtain ⟨_,_,ret,src,dst,sp,_⟩ := h.start.enter
  obtain ⟨_,_,ret',src',dst',sp',_⟩ := g.start.enter
  exact left.public right (sp.trans (stack.trans sp'.symm))
    (src.trans src'.symm) (dst.trans dst'.symm) (ret.trans ret'.symm)

theorem Site.pair {i j : CPU} {headLog : Events} {body : NativeHash.Log}
    {first : HashStage.Site ctx r v.blobs.size a i} {second : HashStage.Site ctx r v.blobs.size a j}
    (h : Site ctx r v.blobs.size s) (g : Site ctx r v.blobs.size t)
    (left : HashStage.Complete (v := v) first headLog body s)
    (right : HashStage.Complete (v := v) second headLog body t)
    (stack : i.reg 2 = j.reg 2) (ready : Ready r v.capacity v.blobs.size)
    (extent : 24 + 131072*v.blobs.size < 2^64) :
    ∃ args log u z, Complete v a h args log u ∧ Complete v a g args log z := by
  have msg := Transcript.layout ready left.rows.toPrefix.aligned extent
  have sp := left.stack.trans (stack.trans right.stack.symm)
  obtain ⟨l,u,p⟩ := invoke h.call
  obtain ⟨k,z,q⟩ := invoke g.call
  have eq := h.same g sp p q
  subst k
  refine ⟨_,_,u,z,h.finish msg ready left.rows left.value p,?_⟩
  have same : front ctx s = front ctx t := h.start.trace g.start sp
  rw [same]
  exact g.finish msg ready right.rows right.value q

#print axioms Site.same
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
