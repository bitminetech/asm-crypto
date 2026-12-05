import Proofs.BlsFp2Square.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2SquareDecode

namespace Crypto.BlsFp2Square.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2squareDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2squareDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2Square.RISCV64
