import Proofs.BlsIsoMapG2.RISCVCode
import Proofs.BlsFp2Mul.RISCVSail
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode

namespace Crypto.BlsIsoMapG2.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsisomapg2DecodeAtStarts machine profile offset
  rw [← Option.some.inj blsisomapg2DecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsIsoMapG2.RISCV64
