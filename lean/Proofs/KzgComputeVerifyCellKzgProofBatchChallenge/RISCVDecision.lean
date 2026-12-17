import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapture
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVGuardKept
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

structure Arguments (s : CPU) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.reg 10#5 = b.commitments.region.base
  commitmentIndices : s.reg 11#5 = b.commitmentIndices.region.base
  cellIndices : s.reg 12#5 = b.cellIndices.region.base
  cells : s.reg 13#5 = b.cells.region.base
  proofs : s.reg 14#5 = b.proofs.region.base
  dest : s.reg 15#5 = b.scratch.base
  result : s.reg 16#5 = b.challenge

structure BlockInputs (s : CPU) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.reg 9#5 = b.commitments.region.base
  commitmentIndices : s.reg 18#5 = b.commitmentIndices.region.base
  cellIndices : s.reg 19#5 = b.cellIndices.region.base
  cells : s.reg 20#5 = b.cells.region.base
  proofs : s.reg 21#5 = b.proofs.region.base
  dest : s.reg 22#5 = b.scratch.base
  result : s.reg 23#5 = b.challenge
  m : s.reg 24#5 = BitVec.ofNat 64 q.m
  n : s.reg 25#5 = BitVec.ofNat 64 q.n

variable {s u : CPU} {b : Buffers} {q : Request}

theorem Arguments.captured (a : Arguments s b q) (c : Captured s u) :
    BlockInputs u b q ∧ u.reg 7#5 = BitVec.ofNat 64 q.m + BitVec.ofNat 64 q.n := by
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

def tested (s : CPU) := guardRun (run capture s)

theorem Arguments.test (a : Arguments s b q) (v : b.Valid q) :
    Captured s (run capture s) ∧ GuardKept (run capture s) (tested s) ∧
    BlockInputs (tested s) b q ∧
    (tested s).pc = s.pc + if b.scratch.bytes < required q then 394#64 else 44#64 := by
  have c := capture_effect s
  obtain ⟨pre,counts⟩ := a.captured c
  have keep := guard_kept (run capture s)
  have pc := capacity_pc _ q.m q.n v.commitments.bound v.commitmentIndices.bound counts
  refine ⟨c,keep,pre.kept keep,?_⟩
  rw [show (run capture s).reg 22 = b.scratch.base from pre.dest,pre.headers.capacity,c.pc,BitVec.add_assoc] at pc
  rw [tested,pc,required]
  split <;> rfl

#print axioms Arguments.test
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
