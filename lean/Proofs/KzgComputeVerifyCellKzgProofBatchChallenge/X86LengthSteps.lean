import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LengthInputs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

variable {s : Cpu} {b : Buffers} {q : Request}

def testA (s : Cpu) := execute ((sizeA.drop 2) ++ matchA) s

theorem LengthInputs.stepA (a : LengthInputs s b q) (v : b.Valid q)
    (target : canonical (s.rip + 442#64) = true) :
    LengthInputs (testA s) b q ∧ Unchanged s (testA s) ∧
    (testA s).rip = s.rip + if q.cellIndices.size = q.n then 11#64 else 442#64 := by
  rw [testA,matchA_effect s a.live target]
  obtain ⟨next,keep⟩ := a.next (s.mem.readSize .q (s.regs.get .r12 + 16#64)) 11#64 442#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,a.count,byteView_read64,a.cellIndices,a.headers.cellIndices.2.2,
    exact_word v.cellIndices.bound (by decide) v.commitmentIndices.bound]

def testB (s : Cpu) := execute (sizeB ++ matchB) s

theorem LengthInputs.stepB (a : LengthInputs s b q) (v : b.Valid q)
    (target : canonical (s.rip + 431#64) = true) :
    LengthInputs (testB s) b q ∧ Unchanged s (testB s) ∧
    (testB s).rip = s.rip + if q.cells.size = q.n then 10#64 else 431#64 := by
  rw [testB,matchB_effect s a.live target]
  obtain ⟨next,keep⟩ := a.next (s.mem.readSize .q (s.regs.get .r13 + 16#64)) 10#64 431#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,a.count,byteView_read64,a.cells,a.headers.cells.2.2,
    exact_word v.cells.bound (by decide) v.commitmentIndices.bound]

def testC (s : Cpu) := execute (sizeC ++ matchC) s

theorem LengthInputs.stepC (a : LengthInputs s b q) (v : b.Valid q)
    (target : canonical (s.rip + 421#64) = true) :
    LengthInputs (testC s) b q ∧ Unchanged s (testC s) ∧
    (testC s).rip = s.rip + if q.proofs.size = q.n then 10#64 else 421#64 := by
  rw [testC,matchC_effect s a.live target]
  obtain ⟨next,keep⟩ := a.next (s.mem.readSize .q (s.regs.get .r14 + 16#64)) 10#64 421#64
  refine ⟨next,keep,?_⟩
  simp only [lengthState,a.count,byteView_read64,a.proofs,a.headers.proofs.2.2,
    exact_word v.proofs.bound (by decide) v.commitmentIndices.bound]

#print axioms LengthInputs.stepA
#print axioms LengthInputs.stepB
#print axioms LengthInputs.stepC
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
