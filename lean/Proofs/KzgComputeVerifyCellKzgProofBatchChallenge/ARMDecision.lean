import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapture
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMGuardKept
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

structure Arguments (s : State) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.readReg64 .x0 = b.commitments.region.base
  commitmentIndices : s.readReg64 .x1 = b.commitmentIndices.region.base
  cellIndices : s.readReg64 .x2 = b.cellIndices.region.base
  cells : s.readReg64 .x3 = b.cells.region.base
  proofs : s.readReg64 .x4 = b.proofs.region.base
  dest : s.readReg64 .x5 = b.scratch.base
  result : s.readReg64 .x6 = b.challenge
  readM : s.mem.canRead (b.commitments.region.base + 16#64) 8 = true
  readN : s.mem.canRead (b.commitmentIndices.region.base + 16#64) 8 = true
  readSpace : s.mem.canRead b.scratch.base 8 = true

structure BlockInputs (s : State) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.readReg64 .x19 = b.commitments.region.base
  commitmentIndices : s.readReg64 .x20 = b.commitmentIndices.region.base
  cellIndices : s.readReg64 .x21 = b.cellIndices.region.base
  cells : s.readReg64 .x22 = b.cells.region.base
  proofs : s.readReg64 .x23 = b.proofs.region.base
  dest : s.readReg64 .x24 = b.scratch.base
  result : s.readReg64 .x25 = b.challenge
  m : s.readReg64 .x26 = BitVec.ofNat 64 q.m
  n : s.readReg64 .x27 = BitVec.ofNat 64 q.n

variable {s u : State} {b : Buffers} {q : Request}

theorem Arguments.captured (a : Arguments s b q) (c : Captured s u) :
    BlockInputs u b q ∧ u.readReg64 .x9 = BitVec.ofNat 64 q.m + BitVec.ofNat 64 q.n := by
  have m := c.m
  have n := c.n
  rw [a.commitments,a.headers.commitments.2.2] at m
  rw [a.commitmentIndices,a.headers.commitmentIndices.2.2] at n
  refine ⟨⟨by rw [c.memory]; exact a.headers,by rw [c.memory]; exact a.payload,
    c.commitments.trans a.commitments,
    c.commitmentIndices.trans a.commitmentIndices,
    c.cellIndices.trans a.cellIndices,
    c.cells.trans a.cells,
    c.proofs.trans a.proofs,
    c.dest.trans a.dest,
    c.result.trans a.result,
    m,n⟩,?_⟩
  rw [c.counts,m,n]

theorem BlockInputs.kept (a : BlockInputs s b q) (c : GuardKept s u) :
    BlockInputs u b q := by
  refine ⟨by rw [c.memory]; exact a.headers,by rw [c.memory]; exact a.payload,
    c.commitments.trans a.commitments,
    c.commitmentIndices.trans a.commitmentIndices,
    c.cellIndices.trans a.cellIndices,
    c.cells.trans a.cells,
    c.proofs.trans a.proofs,
    c.dest.trans a.dest,
    c.result.trans a.result,
    c.m.trans a.m,c.n.trans a.n⟩

def tested (s : State) := guardRun (runDecoded capture s)

theorem Arguments.test (a : Arguments s b q) (v : b.Valid q) :
    Captured s (runDecoded capture s) ∧ GuardKept (runDecoded capture s) (tested s) ∧
    BlockInputs (tested s) b q ∧
    (tested s).pc = s.pc + if b.scratch.bytes < required q then 436#64 else 60#64 := by
  have c := capture_effect s (by rw [a.commitments];exact a.readM)
    (by rw [a.commitmentIndices];exact a.readN)
  obtain ⟨pre,counts⟩ := a.captured c
  have read : (runDecoded capture s).mem.canRead ((runDecoded capture s).readReg64 .x24) 8 = true := by
    rw [pre.dest,c.memory]
    exact a.readSpace
  have keep := guard_kept _ read
  have pc := capacity_pc _ q.m q.n v.commitments.bound v.commitmentIndices.bound counts read
  refine ⟨c,keep,pre.kept keep,?_⟩
  rw [pre.dest,pre.headers.capacity,c.pc,BitVec.add_assoc] at pc
  rw [tested,pc,required]
  split <;> rfl

#print axioms Arguments.test
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
