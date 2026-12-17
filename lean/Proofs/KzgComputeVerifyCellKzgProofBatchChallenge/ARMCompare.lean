import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoopHead
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

variable {s u : State} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

def testOffset : Phase → BitVec 64
  | .commit => 192#64
  | .index => 240#64
  | .proof => 288#64
  | .cell => 328#64

def passBytes : Phase → BitVec 64
  | .commit => 8#64
  | .index => 8#64
  | .proof => 8#64
  | .cell => 8#64

def exitBytes : Phase → BitVec 64
  | .commit => 44#64
  | .index => 28#64
  | .proof => 36#64
  | .cell => 36#64

def compareCount (s : State) : Phase → State
  | .commit => runDecoded (commitTest ++ commitExit) s
  | .index => runDecoded (indexTest ++ indexExit) s
  | .proof => runDecoded (proofTest ++ proofExit) s
  | .cell => runDecoded (cellTest ++ cellExit) s

structure Compared (s u : State) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  head : AtHead u b q p i
  stable : Unchanged s u
  pc : u.pc = s.pc + if i < p.count q then passBytes p else exitBytes p

theorem AtHead.compare (h : AtHead s b q p i) :
    Compared s (compareCount s p) b q p i := by
  have pos := h.position
  unfold cursor at pos
  have bound := p.test h.data.ready.toValid h.bound
  obtain ⟨d,_,lim⟩ := h
  cases p <;> simp only [compareCount,commitExit_effect,indexExit_effect,proofExit_effect,cellExit_effect]
  all_goals
    refine ⟨⟨⟨d.ready,d.payload,d.table,d.commitments,d.commitmentIndices,d.cellIndices,
      d.cells,d.proofs,d.dest,d.result,d.m,d.n⟩,pos,lim⟩,⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩,?_⟩
    simp only [Phase.count] at bound
    simp only [boundState,State.setPC,Phase.count,passBytes,exitBytes,pos,d.m,d.n,bound]

#print axioms AtHead.compare
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
