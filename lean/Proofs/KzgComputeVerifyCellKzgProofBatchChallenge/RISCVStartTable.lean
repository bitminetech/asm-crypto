import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVScreen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

variable {s u : CPU} {b : Buffers} {q : Request}

def installed (s : CPU) := run request s

theorem LengthInputs.place (a : LengthInputs s b q) (v : b.Ready q) :
    let u := installed s
    Placed s u b q ∧ b.Payload q u.mem ∧ b.Built q u.mem 0 := by
  have raw : Raw s b q :=
    ⟨a.headers.lists,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
      a.result,a.m,a.n⟩
  have placed := request_effect s b q raw
  dsimp only [installed]
  refine ⟨placed,?_⟩
  rw [placed.memory]
  exact v.installed a.payload

#print axioms LengthInputs.place
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
