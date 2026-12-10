import Proofs.BlsG1Uncompress.RISCVSquareStandardCall
import Proofs.BlsG1Uncompress.RISCVCubeStandardCall
import Proofs.BlsG1Uncompress.RISCVAddStandardReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)

theorem square_entered_saved (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ squareStandardSetup, op.registerTarget ≠ some r) (notLink : r ≠ 1#5) :
    (squareStandardEntered base s).reg r = s.reg r := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute squareStandardSetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ kept
  have ne : 1 ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold squareStandardEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have ne' : (1#5).toNat ≠ r.toNat := ne
  simp only [ne', ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

theorem cube_entered_saved (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ cubeStandardSetup, op.registerTarget ≠ some r) (notLink : r ≠ 1#5) :
    (cubeStandardEntered base s).reg r = s.reg r := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute cubeStandardSetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ kept
  have ne : 1 ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold cubeStandardEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have ne' : (1#5).toNat ≠ r.toNat := ne
  simp only [ne', ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

theorem add_entered_saved (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ addStandardSetup, op.registerTarget ≠ some r) (notLink : r ≠ 1#5) :
    (addStandardEntered base s).reg r = s.reg r := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute addStandardSetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ kept
  have ne : 1 ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold addStandardEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have ne' : (1#5).toNat ≠ r.toNat := ne
  simp only [ne', ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

end Crypto.BlsG1Uncompress.RISCV64
