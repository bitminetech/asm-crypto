import Proofs.BlsFp2SquareStandard.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2SquareStandardDecode

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Image
open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2squarestandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2squarestandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2SquareStandard.RISCV64
