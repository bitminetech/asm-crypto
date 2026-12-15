import Proofs.BlsFinalExponentiation.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode

namespace Crypto.BlsFinalExponentiation.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfinalexponentiationDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfinalexponentiationDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFinalExponentiation.RISCV64
