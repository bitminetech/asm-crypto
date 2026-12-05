import Proofs.BlsFp12CyclotomicSquare.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12cyclotomicsquareDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12cyclotomicsquareDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12CyclotomicSquare.RISCV64
