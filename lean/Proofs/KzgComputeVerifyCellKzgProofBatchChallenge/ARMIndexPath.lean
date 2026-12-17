import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)


variable {s u : State} {b : Buffers} {q : Request} {base : BitVec 64} {i : Fin q.n}

theorem index_steady (s : State)
    : Unchanged s (advanceLoop s .index) := by
  rw [advanceLoop,index_advance]
  exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩

inductive IndexLeg (base : BitVec 64) (b : Buffers) (q : Request) (i : Fin q.n) (s : State) : Prop
  | more (good : q.indexOK i) (head : AtHead s b q .index (i.val+1))
      (pc : Located base .indexBound s)
  | stop (bad : ¬ q.indexOK i) (work : Working s b q q.m)
      (pc : Located base (.leave .badIndex) s)

theorem AtHead.index_leg (a : AtHead s b q .index i.val)
    (pos : Located base .indexBound s)
    (read : s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    ∃ xs u, Path base s xs u ∧ xs.length ≤ 3 ∧ Unchanged s u ∧ IndexLeg base b q i u := by
  obtain ⟨path,c,check⟩ := a.item i.isLt pos
  let v := compareCount s .index
  let w := runDecoded (readIndex ++ indexBad) v
  have position : Located base .indexCheck v := check
  have part : Path base v [(.indexCheck,v)] w := Walk.one position
  unfold Located at position
  have ok : v.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true := by
    unfold v
    rw [c.stable.memory]
    exact read
  obtain ⟨dest,kept,work,counter⟩ := c.index_check (i := i) ok
  change w.pc = v.pc + _ at dest
  have steady := c.stable.trans kept
  rw [position,BitVec.add_assoc] at dest
  by_cases good : q.commitmentIndices[i.val].toNat < q.m
  · rw [if_pos good] at dest
    have next : Located base (nextBlock .index) w := dest
    obtain ⟨step,head,pc⟩ := Working.next (p := .index) (i := i.val) work counter i.isLt next
    have same := index_steady w
    exact ⟨_,_,(path.append part).append step,by simp,steady.trans same,.more good head pc⟩
  · rw [if_neg good] at dest
    exact ⟨_,_,path.append part,by simp,steady,.stop good work dest⟩

#print axioms AtHead.index_leg
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
