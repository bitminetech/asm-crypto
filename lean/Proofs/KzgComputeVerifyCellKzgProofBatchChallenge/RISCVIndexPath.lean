import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)


variable {s u : CPU} {b : Buffers} {q : Request} {base : BitVec 64} {i : Fin q.n}

theorem index_steady (s : CPU)
    : Unchanged s (advanceLoop s .index) := by
  rw [advanceLoop,index_advance]
  constructor <;> simp (config := {decide := true}) [increment,CPU.reg,CPU.put]

inductive IndexLeg (base : BitVec 64) (b : Buffers) (q : Request) (i : Fin q.n) (s : CPU) : Prop
  | more (good : q.indexOK i) (head : AtHead s b q .index (i.val+1))
      (pc : Located base .indexBound s)
  | stop (bad : ¬ q.indexOK i) (work : Working s b q q.m)
      (pc : Located base (.leave .badIndex) s)

theorem AtHead.index_leg (a : AtHead s b q .index i.val)
    (pos : Located base .indexBound s) :
    ∃ xs u, Path base s xs u ∧ xs.length ≤ 3 ∧ Unchanged s u ∧ IndexLeg base b q i u := by
  obtain ⟨path,c,check⟩ := a.item i.isLt pos
  let v := compareCount s .index
  let w := run (readIndex ++ indexBad) v
  have position : Located base .indexCheck v := check
  have part : Path base v [(.indexCheck,v)] w := Walk.one position
  unfold Located at position
  obtain ⟨dest,kept,work,counter⟩ := c.index_check (i := i)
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
