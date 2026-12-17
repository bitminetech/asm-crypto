import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoopHead
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

variable {s u : CPU} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

def testOffset : Phase → BitVec 64
  | .commit => 166#64
  | .index => 216#64
  | .proof => 252#64
  | .cell => 284#64

def passBytes : Phase → BitVec 64
  | .commit => 4#64
  | .index => 4#64
  | .proof => 4#64
  | .cell => 4#64

def exitBytes : Phase → BitVec 64
  | .commit => 48#64
  | .index => 22#64
  | .proof => 30#64
  | .cell => 32#64

def compareCount (s : CPU) : Phase → CPU
  | .commit => run commitExit s
  | .index => run indexExit s
  | .proof => run proofExit s
  | .cell => run cellExit s

structure Compared (s u : CPU) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  head : AtHead u b q p i
  stable : Unchanged s u
  pc : u.pc = s.pc + if i < p.count q then passBytes p else exitBytes p

theorem AtHead.advanced (h : AtHead s b q p i) (n : Nat) : AtHead (s.advance n) b q p i := by
  obtain ⟨d,pos,lim⟩ := h
  refine ⟨⟨d.ready,d.payload,d.table,d.commitments,d.commitmentIndices,d.cellIndices,
    d.cells,d.proofs,d.dest,d.result,d.m,d.n⟩,?_,lim⟩
  cases p <;> exact pos

theorem AtHead.compare (h : AtHead s b q p i) :
    Compared s (compareCount s p) b q p i := by
  have pos := h.position
  have bound := p.test h.data.ready.toValid h.bound
  have m : s.reg 24 = BitVec.ofNat 64 q.m := h.data.m
  have n : s.reg 25 = BitVec.ofNat 64 q.n := h.data.n
  cases p <;> simp only [compareCount,commitExit_effect,indexExit_effect,proofExit_effect,cellExit_effect]
  all_goals refine ⟨h.advanced _,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  all_goals
    simp only [Phase.count] at bound
    simp only [cursor] at pos
    first | change s.reg 26 = BitVec.ofNat 64 i at pos | change s.reg 6 = BitVec.ofNat 64 i at pos
    simp only [pc_advance,Phase.count,passBytes,exitBytes,pos,m,n,bound]
    split <;> rfl

#print axioms AtHead.compare
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
