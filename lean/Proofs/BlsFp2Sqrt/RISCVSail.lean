import Proofs.BlsFp2Sqrt.RISCVCode
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode

namespace Crypto.BlsFp2Sqrt.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2sqrtDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2sqrtDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2Sqrt.RISCV64
