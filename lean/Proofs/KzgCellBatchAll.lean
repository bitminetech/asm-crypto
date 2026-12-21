import Proofs.KzgVerifyCellKzgProofBatch.ARMEqual
import Proofs.KzgVerifyCellKzgProofBatch.X86Equal
import Proofs.KzgVerifyCellKzgProofBatch.RISCVEqual
import Proofs.KzgRecoverCellsAndKzgProofs.ARMEqual
import Proofs.KzgRecoverCellsAndKzgProofs.X86Equal
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVEqual

set_option autoImplicit false
open Crypto.Baseline

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.kzg_verify_cell_kzg_proof_batch
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.kzg_verify_cell_kzg_proof_batch

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.kzg_verify_cell_kzg_proof_batch
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.kzg_verify_cell_kzg_proof_batch

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.ADX.kzg_verify_cell_kzg_proof_batch
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.ADX.kzg_verify_cell_kzg_proof_batch

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.kzg_verify_cell_kzg_proof_batch
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.kzg_verify_cell_kzg_proof_batch

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.kzg_recover_cells_and_kzg_proofs
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.kzg_recover_cells_and_kzg_proofs

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.kzg_recover_cells_and_kzg_proofs
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.kzg_recover_cells_and_kzg_proofs

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.ADX.kzg_recover_cells_and_kzg_proofs
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.ADX.kzg_recover_cells_and_kzg_proofs

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.kzg_recover_cells_and_kzg_proofs
example : Stateless.Equal requirements := equal
#print axioms equal
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.kzg_recover_cells_and_kzg_proofs
