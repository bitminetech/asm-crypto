import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Phase
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMScreened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBounds
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

structure Working (s : State) (b : Buffers) (q : Request) (k : Nat) : Prop where
  ready : b.Ready q
  payload : b.Payload q s.mem
  table : b.Built q s.mem k
  commitments : s.readReg64 .x19 = b.commitments.data
  commitmentIndices : s.readReg64 .x20 = b.commitmentIndices.data
  cellIndices : s.readReg64 .x21 = b.cellIndices.data
  cells : s.readReg64 .x22 = b.cells.data
  proofs : s.readReg64 .x23 = b.proofs.data
  dest : s.readReg64 .x24 = b.request.base
  result : s.readReg64 .x25 = b.challenge
  m : s.readReg64 .x26 = BitVec.ofNat 64 q.m
  n : s.readReg64 .x27 = BitVec.ofNat 64 q.n

def cursor (s : State) (_ : Phase) : BitVec 64 := s.readReg64 .x28

structure AtHead (s : State) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  data : Working s b q (p.filled q i)
  position : cursor s p = BitVec.ofNat 64 i
  bound : i ≤ p.count q

variable {s u : State} {b : Buffers} {q : Request}

theorem LengthInputs.start (a : LengthInputs s b q) (v : b.Ready q)
    (permissions : PlacementGrants s b) :
    Placed s (installed s) b q ∧ AtHead (installed s) b q .commit 0 := by
  obtain ⟨p,raw,built⟩ := a.place v permissions
  exact ⟨p,⟨⟨v,raw,built,p.commitments,p.commitmentIndices,p.cellIndices,p.cells,p.proofs,
    p.dest,p.result,p.m,p.n⟩,p.cursor,Nat.zero_le _⟩⟩

#print axioms LengthInputs.start
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
