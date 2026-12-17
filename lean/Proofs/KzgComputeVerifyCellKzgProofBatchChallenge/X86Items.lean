import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86NestedReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ParserAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region)
open Crypto.Reference.KzgCellIndices (check)
namespace Iteration

def size (q : Request) : Iteration → Nat
  | .commit => q.m
  | .proof => q.proofs.size
  | .cell => q.cells.size

def validItem (q : Request) : (j : Iteration) → Fin (size q j) → Prop
  | .commit => q.commitOK
  | .proof => q.proofOK
  | .cell => q.cellOK

def failure : Iteration → BitVec 64
  | .commit => 13
  | .proof => 14
  | .cell => 10

def prior (q : Request) : Iteration → Prop
  | .commit => True
  | .proof => Scanned q.commitOK none ∧ Scanned q.indexOK none ∧
      check (indexBytes q.cellIndices) = .ok
  | .cell => Scanned q.commitOK none ∧ Scanned q.indexOK none ∧
      check (indexBytes q.cellIndices) = .ok ∧ Scanned q.proofOK none

variable {s u v w : Cpu} {b : Buffers} {q : Request} {base : Address}

theorem count_eq (j : Iteration) (len : Lengths q) : j.size q = j.phase.count q := by
  cases j with
  | commit => rfl
  | proof => exact len.2.2
  | cell => exact len.2.1

theorem reject (j : Iteration) (before : j.prior q) {i : Fin (j.size q)}
    (failed : Scanned (j.validItem q) (some i)) : Rejection q j.failure := by
  cases j with
  | commit => exact .commitment i failed
  | proof => exact .proof before.1 before.2.1 before.2.2 i failed
  | cell => exact .cell before.1 before.2.1 before.2.2.1 before.2.2.2 i failed

def Arguments (base : Address) (b : Buffers) (i : Nat) (v : Cpu) : Iteration → Prop
  | .commit => v.regs.get .rdi = (b.commitments.item 48 i).base ∧ v.regs.get .rsi = b.point.base
  | .proof => v.regs.get .rdi = (b.proofs.item 48 i).base ∧ v.regs.get .rsi = b.point.base
  | .cell => v.regs.get .rdi = (b.cells.item 2048 i).base ∧
      v.regs.get .rsi = (countLiteral base).base ∧ v.regs.get .rdx = b.values.base

structure Pending (base : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat)
    (v : Cpu) : Prop where
  pc : AtCall base j.site.call v
  args : j.Arguments base b k v
  work : Working v b q (j.phase.filled q (k+1))
  index : cursor v j.phase = BitVec.ofNat 64 k

theorem prepare (j : Iteration) (i : Fin (j.size q))
    (h : AtHead s b q j.phase i.val) (pos : Located base (testBlock j.phase) s) (valid : BranchTargets base)
    : let u := compareCount s j.phase
      ∃ v, Path base s [(testBlock j.phase,s),(itemBlock j.phase,u)] v ∧
        Compared s u b q j.phase i.val ∧ Pending base b q j i.val v ∧ v.regs.get .rsp = s.regs.get .rsp := by
  have bound : i.val < j.phase.count q := by rw [← j.count_eq h.data.ready.lengths];exact i.isLt
  cases j with
  | commit =>
    obtain ⟨path,call,c,a,d,k⟩ := AtHead.commit_call (i := i) h pos valid
    exact ⟨_,path,c,⟨call,⟨a.input,a.point⟩,d,k⟩,a.stack.trans c.stable.stack⟩
  | proof =>
    obtain ⟨path,call,c,a,d,k⟩ := AtHead.proof_call (i := ⟨i.val,bound⟩) h pos valid
    exact ⟨_,path,c,⟨call,⟨a.input,a.point⟩,d,k⟩,a.stack.trans c.stable.stack⟩
  | cell =>
    obtain ⟨path,call,c,a,out,d,k⟩ := AtHead.parse_call (i := ⟨i.val,bound⟩) h pos valid
    exact ⟨_,path,c,⟨call,⟨a.first,a.second,out⟩,d,k⟩,a.stack.trans c.stable.stack⟩

#print axioms reject
#print axioms prepare
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
