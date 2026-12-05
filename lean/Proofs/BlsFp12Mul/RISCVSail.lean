import Proofs.BlsFp12Mul.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12MulDecode

namespace Crypto.BlsFp12Mul.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12mulDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12mulDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12Mul.RISCV64
