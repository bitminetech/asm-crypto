import Proofs.BlsG1Affine.RISCVCode
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG1AffineDecode

namespace Crypto.BlsG1Affine.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsg1affineDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsg1affineDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG1Affine.RISCV64
