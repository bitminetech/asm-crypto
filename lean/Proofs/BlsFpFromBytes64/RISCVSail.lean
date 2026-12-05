import Proofs.BlsFpFromBytes64.RISCVCode
import Proofs.BlsFpMul.RISCVSail
import Proofs.BlsFpAdd.RISCVPath
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode

namespace Crypto.BlsFpFromBytes64.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfpfrombytes64DecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfpfrombytes64DecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFpFromBytes64.RISCV64
