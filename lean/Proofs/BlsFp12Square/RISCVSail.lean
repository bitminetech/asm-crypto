import Proofs.BlsFp12Square.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12SquareDecode

namespace Crypto.BlsFp12Square.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12squareDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12squareDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12Square.RISCV64
