import Proofs.BlsFp2Inverse.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2InverseDecode

namespace Crypto.BlsFp2Inverse.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2inverseDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2inverseDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp2Inverse.RISCV64
