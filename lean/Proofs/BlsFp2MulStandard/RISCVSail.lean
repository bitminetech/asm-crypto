import Proofs.BlsFp2MulStandard.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2MulStandardDecode

namespace Crypto.BlsFp2MulStandard.RISCV64

open Image
open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2mulstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2mulstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2MulStandard.RISCV64
