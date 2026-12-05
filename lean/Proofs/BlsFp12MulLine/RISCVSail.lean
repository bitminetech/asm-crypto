import Proofs.BlsFp12MulLine.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode

namespace Crypto.BlsFp12MulLine.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12mullineDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12mullineDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12MulLine.RISCV64
