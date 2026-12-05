import Proofs.BlsFp2MulFp.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2MulFpDecode

namespace Crypto.BlsFp2MulFp.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2mulfpDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2mulfpDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2MulFp.RISCV64
