import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)


open Crypto.Baseline (Address)
namespace IndexMark
variable {s u t : State} {b : Buffers} {q : Request} {base : Address}
  {xs : List (IndexMark q × State)} {labels : List (IndexMark q)}

def publicEvents (b : Buffers) (base sp : Address) (mark : IndexMark q) : Trace :=
  events b (base + BitVec.ofNat 64 mark.block.offset) sp mark

theorem history (path : Journey base b q s xs u)
    (read : ∀ i : Fin q.n, s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    Walk.trace Block.trace (xs.map erase) =
      (xs.map Prod.fst).flatMap (publicEvents b base (s.sp)) := by
  induction path with
  | nil => rfl
  | @cons j s out tail site rest ih =>
    obtain ⟨pos,active,kept⟩ := site
    unfold Located at pos
    specialize ih (by rw [kept.memory];exact read)
    rw [kept.stack] at ih
    simp only [List.map_cons,Walk.trace,List.flatMap_cons,erase] at ih ⊢
    rw [ih,observes j active read,pos]
    rfl

theorem along (path : Journey base b q s xs u) :
    ∀ z ∈ xs, z.2.mem = s.mem ∧ z.2.sp = s.sp ∧ allowed base b z.1 z.2 := by
  induction path with
  | nil => simp
  | cons site _ ih =>
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨rfl,rfl,site⟩
    obtain ⟨mem,stack,ok⟩ := ih _ later
    exact ⟨mem.trans site.2.2.memory,stack.trans site.2.2.stack,ok⟩

theorem Recorded.observation (h : Recorded base b q s labels u)
    (read : ∀ i : Fin q.n, s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    ∃ ys, Path base s ys u ∧ Walk.trace Block.trace ys =
      labels.flatMap (publicEvents b base (s.sp)) ∧
      (Walk.trace Block.trace ys).length ≤ labels.length * 32 ∧
      ∀ z ∈ ys, z.2.mem = s.mem ∧ z.2.sp = s.sp ∧
        ∃ j : IndexMark q, z.1 = j.block ∧ allowed base b j z.2 := by
  obtain ⟨_,steps,journey,rfl⟩ := h
  refine ⟨_,path journey,history journey read,?_,?_⟩
  · have bound := Walk.bounded Block.trace Block.trace_bound (steps.map erase)
    simpa only [List.length_map] using bound
  · intro z hit
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp hit
    obtain ⟨mem,stack,ok⟩ := along journey _ member
    exact ⟨mem,stack,p.1,rfl,ok⟩

theorem shared
    (left : Start base b q 0 s) (right : Start base b q 0 t)
    (stack : s.sp = t.sp) :
    ∃ a d result ys zs, Path base s ys a ∧ Path base t zs d ∧
      Scanned q.indexOK result ∧ EndAt base b q result a ∧ EndAt base b q result d ∧
      Unchanged s a ∧ Unchanged t d ∧
      Walk.trace Block.trace ys = Walk.trace Block.trace zs ∧
      (Walk.trace Block.trace ys).length ≤ (q.n * 3 + 1) * 32 := by
  obtain ⟨a,d,labels,result,l,r,verdict,endA,endD,cost⟩ := pair left right
  obtain ⟨ys,p,obs,bound,_⟩ := l.observation left.2.2
  obtain ⟨zs,z,toTrace,_⟩ := r.observation right.2.2
  refine ⟨a,d,result,ys,zs,p,z,verdict,endA,endD,l.1,r.1,?_,bound.trans (Nat.mul_le_mul_right _ cost)⟩
  rw [obs,toTrace,stack]

#print axioms Recorded.observation
#print axioms shared
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
