import Proofs.BlsFp6MulStandard.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode

namespace Crypto.BlsFp6MulStandard.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp6mulstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp6mulstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp6MulStandard.RISCV64
