import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDecision
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengths
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

structure LengthInputs (s : State) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.readReg64 .x19 = b.commitments.region.base
  commitmentIndices : s.readReg64 .x20 = b.commitmentIndices.region.base
  cellIndices : s.readReg64 .x21 = b.cellIndices.region.base
  cells : s.readReg64 .x22 = b.cells.region.base
  proofs : s.readReg64 .x23 = b.proofs.region.base
  dest : s.readReg64 .x24 = b.request.base
  result : s.readReg64 .x25 = b.challenge
  m : s.readReg64 .x26 = BitVec.ofNat 64 q.m
  n : s.readReg64 .x27 = BitVec.ofNat 64 q.n

structure Unchanged (s u : State) : Prop where
  memory : u.mem = s.mem
  stack : u.sp = s.sp
  status : u.status = s.status
  fixed : FixedCPU s u

variable {s u w : State} {b : Buffers} {q : Request}

theorem Unchanged.trans (a : Unchanged s u) (c : Unchanged u w) : Unchanged s w :=
  ⟨c.memory.trans a.memory,c.stack.trans a.stack,c.status.trans a.status,a.fixed.trans c.fixed⟩

def beginLengths (s : State) := runDecoded (sizeA.take 1) s

theorem BlockInputs.begin_lengths (a : BlockInputs s b q) :
    LengthInputs (beginLengths s) b q ∧ Unchanged s (beginLengths s) ∧
    (beginLengths s).pc = s.pc + 4#64 := by
  have dest : s.readReg64 .x24 + 8#64 = b.request.base := by rw [a.dest];rfl
  have first : beginLengths s =
      (s.writeReg64 .x24 (s.readReg64 .x24 + 8#64)).advancePC := by
    rw [beginLengths,sizeA_bytes]
    simp (config := {decide := true}) [sizeAOps,runDecoded,execInstWithSvc,execAddSubImm,
      evalAddSub,addWithCarry64_add,State.readReg,State.writeReg]
  rw [first]
  exact ⟨⟨a.headers,a.payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,
    a.proofs,dest,a.result,a.m,a.n⟩,⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩,rfl⟩

theorem LengthInputs.next (a : LengthInputs s b q) (value : BitVec 64) (bad : BitVec 64) :
    let u := lengthState s value bad
    LengthInputs u b q ∧ Unchanged s u := by
  exact ⟨⟨a.headers,a.payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,
    a.proofs,a.dest,a.result,a.m,a.n⟩,⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩⟩

#print axioms BlockInputs.begin_lengths
#print axioms LengthInputs.next
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
