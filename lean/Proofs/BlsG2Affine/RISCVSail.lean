import Proofs.BlsG2Affine.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG2AffineDecode

namespace Crypto.BlsG2Affine.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsg2affineDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsg2affineDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG2Affine.RISCV64
