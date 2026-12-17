import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEarly
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVStartTable
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)

variable {s u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem EntryData.screened (a : EntryData s b q fixed) :
    BeforeWrite s (afterGuard s) ∧ ∃ u, Screen b q s u := by
  obtain ⟨c,k,p,pc⟩ := entry_decision a.arguments a.regions.toValid
  refine ⟨a.opened c k,?_⟩
  exact screen a.regions.toValid p pc

#print axioms EntryData.screened
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
