import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLengthInputs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

variable {s : CPU} {b : Buffers} {q : Request}

def testA (s : CPU) := run ((sizeA.drop 1) ++ matchA) s

theorem LengthInputs.stepA (a : LengthInputs s b q) (v : b.Valid q) :
    LengthInputs (testA s) b q ∧ Unchanged s (testA s) ∧
    (testA s).pc = s.pc + if q.cellIndices.size = q.n then 8#64 else 380#64 := by
  rw [testA,matchA_effect s]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.reg 19 + 16#64)) 380
  refine ⟨next,keep,?_⟩
  simp only [lengthState,pc_advance,Crypto.RISCV64.pc_put,
    show s.reg 19 = b.cellIndices.region.base from a.cellIndices,show s.reg 25 = BitVec.ofNat 64 q.n from a.n,
    a.headers.cellIndices.2.2,exact_word v.cellIndices.bound (by decide) v.commitmentIndices.bound]
  split <;> rfl

def testB (s : CPU) := run (sizeB ++ matchB) s

theorem LengthInputs.stepB (a : LengthInputs s b q) (v : b.Valid q) :
    LengthInputs (testB s) b q ∧ Unchanged s (testB s) ∧
    (testB s).pc = s.pc + if q.cells.size = q.n then 8#64 else 372#64 := by
  rw [testB,matchB_effect s]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.reg 20 + 16#64)) 372
  refine ⟨next,keep,?_⟩
  simp only [lengthState,pc_advance,Crypto.RISCV64.pc_put,
    show s.reg 20 = b.cells.region.base from a.cells,show s.reg 25 = BitVec.ofNat 64 q.n from a.n,
    a.headers.cells.2.2,exact_word v.cells.bound (by decide) v.commitmentIndices.bound]
  split <;> rfl

def testC (s : CPU) := run (sizeC ++ matchC) s

theorem LengthInputs.stepC (a : LengthInputs s b q) (v : b.Valid q) :
    LengthInputs (testC s) b q ∧ Unchanged s (testC s) ∧
    (testC s).pc = s.pc + if q.proofs.size = q.n then 8#64 else 364#64 := by
  rw [testC,matchC_effect s]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.reg 21 + 16#64)) 364
  refine ⟨next,keep,?_⟩
  simp only [lengthState,pc_advance,Crypto.RISCV64.pc_put,
    show s.reg 21 = b.proofs.region.base from a.proofs,show s.reg 25 = BitVec.ofNat 64 q.n from a.n,
    a.headers.proofs.2.2,exact_word v.proofs.bound (by decide) v.commitmentIndices.bound]
  split <;> rfl

#print axioms LengthInputs.stepA
#print axioms LengthInputs.stepB
#print axioms LengthInputs.stepC
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
