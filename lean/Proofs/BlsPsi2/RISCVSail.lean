import Proofs.BlsPsi2.RISCVCode
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsPsi2Decode

namespace Crypto.BlsPsi2.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blspsi2DecodeAtStarts machine profile offset
  rw [← Option.some.inj blspsi2DecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsPsi2.RISCV64
