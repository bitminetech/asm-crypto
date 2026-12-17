import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64} {i : Fin q.n}

theorem index_steady (pos : Located base .indexAdvance s) (valid : BranchTargets base) (live : s.ms = none)
    : Unchanged s (advanceLoop s .index) := by
  have target : canonical (s.rip + (-22#64)) = true := by
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    exact valid .indexBound
  rw [advanceLoop,index_advance s live target]
  exact ⟨rfl,rfl,live⟩

inductive IndexLeg (base : BitVec 64) (b : Buffers) (q : Request) (i : Fin q.n) (s : Cpu) : Prop
  | more (good : q.indexOK i) (head : AtHead s b q .index (i.val+1))
      (pc : Located base .indexBound s)
  | stop (bad : ¬ q.indexOK i) (work : Working s b q q.m)
      (pc : Located base (.leave .badIndex) s)

theorem AtHead.index_leg (a : AtHead s b q .index i.val)
    (pos : Located base .indexBound s) (valid : BranchTargets base) :
    ∃ xs u, Path base s xs u ∧ xs.length ≤ 3 ∧ Unchanged s u ∧ IndexLeg base b q i u := by
  obtain ⟨path,c,check⟩ := a.item i.isLt pos valid
  let v := compareCount s .index
  let w := execute (readIndex ++ indexBad) v
  have position : Located base .indexCheck v := check
  have part : Path base v [(.indexCheck,v)] w := Walk.one position
  unfold Located at position
  have ok : canonical (v.rip + 302#64) = true := by
    rw [position,BitVec.add_assoc]
    exact valid (.leave .badIndex)
  obtain ⟨dest,kept,work,counter⟩ := c.index_check (i := i) ok
  change w.rip = v.rip + _ at dest
  have steady := c.stable.trans kept
  rw [position,BitVec.add_assoc] at dest
  by_cases good : q.commitmentIndices[i.val].toNat < q.m
  · rw [if_pos good] at dest
    have next : Located base (nextBlock .index) w := dest
    obtain ⟨step,head,pc⟩ := Working.next (p := .index) (i := i.val) work counter i.isLt next valid
    have same := index_steady next valid work.live
    exact ⟨_,_,(path.append part).append step,by simp,steady.trans same,.more good head pc⟩
  · rw [if_neg good] at dest
    exact ⟨_,_,path.append part,by simp,steady,.stop good work dest⟩

#print axioms AtHead.index_leg
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
