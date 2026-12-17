import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengthInputs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

variable {s : State} {b : Buffers} {q : Request}

def testA (s : State) := runDecoded ((sizeA.drop 1) ++ matchA) s

theorem LengthInputs.stepA (a : LengthInputs s b q) (v : b.Valid q)
    (read : s.mem.canRead (b.cellIndices.region.base + 16#64) 8 = true) :
    LengthInputs (testA s) b q ∧ Unchanged s (testA s) ∧
    (testA s).pc = s.pc + if q.cellIndices.size = q.n then 12#64 else 404#64 := by
  rw [testA,matchA_effect s (by rw [a.cellIndices]; exact read)]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.readReg64 .x21 + 16#64)) 404#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,State.setPC,a.n,a.cellIndices,a.headers.cellIndices.2.2,
    exact_word v.cellIndices.bound (by decide) v.commitmentIndices.bound]

def testB (s : State) := runDecoded (sizeB ++ matchB) s

theorem LengthInputs.stepB (a : LengthInputs s b q) (v : b.Valid q)
    (read : s.mem.canRead (b.cells.region.base + 16#64) 8 = true) :
    LengthInputs (testB s) b q ∧ Unchanged s (testB s) ∧
    (testB s).pc = s.pc + if q.cells.size = q.n then 12#64 else 392#64 := by
  rw [testB,matchB_effect s (by rw [a.cells]; exact read)]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.readReg64 .x22 + 16#64)) 392#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,State.setPC,a.n,a.cells,a.headers.cells.2.2,
    exact_word v.cells.bound (by decide) v.commitmentIndices.bound]

def testC (s : State) := runDecoded (sizeC ++ matchC) s

theorem LengthInputs.stepC (a : LengthInputs s b q) (v : b.Valid q)
    (read : s.mem.canRead (b.proofs.region.base + 16#64) 8 = true) :
    LengthInputs (testC s) b q ∧ Unchanged s (testC s) ∧
    (testC s).pc = s.pc + if q.proofs.size = q.n then 12#64 else 380#64 := by
  rw [testC,matchC_effect s (by rw [a.proofs]; exact read)]
  obtain ⟨next,keep⟩ := a.next (s.mem.read64 (s.readReg64 .x23 + 16#64)) 380#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,State.setPC,a.n,a.proofs,a.headers.proofs.2.2,
    exact_word v.proofs.bound (by decide) v.commitmentIndices.bound]

#print axioms LengthInputs.stepA
#print axioms LengthInputs.stepB
#print axioms LengthInputs.stepC
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
