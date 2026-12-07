import Proofs.BlsPsi.RISCVCode
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsPsiDecode

namespace Crypto.BlsPsi.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blspsiDecodeAtStarts machine profile offset
  rw [← Option.some.inj blspsiDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsPsi.RISCV64
