import Proofs.BlsFp12CyclotomicSquareStandard.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12cyclotomicsquarestandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12cyclotomicsquarestandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
