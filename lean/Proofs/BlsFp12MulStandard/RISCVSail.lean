import Proofs.BlsFp12MulStandard.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12MulStandardDecode

namespace Crypto.BlsFp12MulStandard.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12mulstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12mulstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12MulStandard.RISCV64
