import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Path
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64} {p : Phase} {i : Nat}

def testBlock : Phase → Block
  | .commit => .commitBound
  | .index => .indexBound
  | .proof => .proofBound
  | .cell => .cellBound

def itemBlock : Phase → Block
  | .commit => .commitArgs
  | .index => .indexCheck
  | .proof => .proofArgs
  | .cell => .parseArgs

def afterBlock : Phase → Block
  | .commit => .startIndex
  | .index => .indicesArgs
  | .proof => .startCell
  | .cell => .hashArgs

def nextBlock : Phase → Block
  | .commit => .commitAdvance
  | .index => .indexAdvance
  | .proof => .proofAdvance
  | .cell => .cellAdvance

theorem test_path (pos : Located base (testBlock p) s) :
    Path base s [(testBlock p,s)] (compareCount s p) := by
  have eq : compareCount s p = (testBlock p).eval s := by cases p <;> rfl
  rw [eq]
  exact Walk.one pos

theorem next_path (pos : Located base (nextBlock p) s) :
    Path base s [(nextBlock p,s)] (advanceLoop s p) := by
  have eq : advanceLoop s p = (nextBlock p).eval s := by cases p <;> rfl
  rw [eq]
  exact Walk.one pos

def BranchTargets (base : BitVec 64) :=
  ∀ block : Block, canonical (base + BitVec.ofNat 64 block.offset) = true

theorem compare_target (valid : BranchTargets base) (pos : Located base (testBlock p) s) :
    canonical (s.rip + exitBytes p) = true := by
  unfold Located at pos
  rw [pos, BitVec.add_assoc]
  have ok := valid (afterBlock p)
  cases p <;> exact ok

theorem AtHead.item (h : AtHead s b q p i) (lt : i < p.count q)
    (pos : Located base (testBlock p) s)
    (valid : BranchTargets base) :
    let u := compareCount s p
    Path base s [(testBlock p,s)] u ∧ Compared s u b q p i ∧ Located base (itemBlock p) u := by
  have c := h.compare (compare_target valid pos)
  refine ⟨test_path pos,c,?_⟩
  unfold Located at pos ⊢
  rw [c.more lt,pos,BitVec.add_assoc]
  cases p <;> rfl

theorem AtHead.exit (h : AtHead s b q p (p.count q))
    (pos : Located base (testBlock p) s)
    (valid : BranchTargets base) :
    let u := compareCount s p
    Path base s [(testBlock p,s)] u ∧ Working u b q q.m ∧ Located base (afterBlock p) u ∧
      Unchanged s u := by
  have c := h.compare (compare_target valid pos)
  refine ⟨test_path pos,c.done.1,?_,c.stable⟩
  unfold Located at pos ⊢
  rw [c.done.2,pos,BitVec.add_assoc]
  cases p <;> rfl

theorem Working.next (h : Working s b q (p.filled q (i+1)))
    (counter : cursor s p = BitVec.ofNat 64 i) (lt : i < p.count q)
    (pos : Located base (nextBlock p) s)
    (valid : BranchTargets base) :
    let u := advanceLoop s p
    Path base s [(nextBlock p,s)] u ∧ AtHead u b q p (i+1) ∧ Located base (testBlock p) u := by
  have back : s.rip + backBytes p = base + BitVec.ofNat 64 (testBlock p).offset := by
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    cases p <;> rfl
  obtain ⟨head,jump⟩ := h.advance counter lt (by rw [back];exact valid _)
  exact ⟨next_path pos,head,jump.trans back⟩

theorem Working.index_path (h : Working s b q q.m) (pos : Located base .startIndex s) :
    let u := execute Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startIndex s
    Path base s [(.startIndex,s)] u ∧ AtHead u b q .index 0 ∧ Located base .indexBound u := by
  obtain ⟨head,pc⟩ := h.startIndex
  refine ⟨Walk.one pos,head,?_⟩
  unfold Located at pos ⊢
  rw [pc,pos,BitVec.add_assoc]
  rfl

theorem Working.proof_path (h : Working s b q q.m) (pos : Located base .startProof s) :
    let u := execute Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startProof s
    Path base s [(.startProof,s)] u ∧ AtHead u b q .proof 0 ∧ Located base .proofBound u := by
  obtain ⟨head,pc⟩ := h.startProof
  refine ⟨Walk.one pos,head,?_⟩
  unfold Located at pos ⊢
  rw [pc,pos,BitVec.add_assoc]
  rfl

theorem Working.cell_path (h : Working s b q q.m) (pos : Located base .startCell s) :
    let u := execute Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startCell s
    Path base s [(.startCell,s)] u ∧ AtHead u b q .cell 0 ∧ Located base .cellBound u := by
  obtain ⟨head,pc⟩ := h.startCell
  refine ⟨Walk.one pos,head,?_⟩
  unfold Located at pos ⊢
  rw [pc,pos,BitVec.add_assoc]
  rfl

#print axioms AtHead.item
#print axioms AtHead.exit
#print axioms Working.next
#print axioms Working.index_path
#print axioms Working.proof_path
#print axioms Working.cell_path
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
