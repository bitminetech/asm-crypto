import Models.BlsAggregateImage
import Proofs.BlsAggregate.RISCVCode
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsAggregateDecode

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsAggregate.RISCV64

open Crypto.BlsAggregate.Image

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsaggregateDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsaggregateDecodeStartsComplete]
  exact List.mem_range.mpr fits

#print axioms wrapper_sail_image

end Crypto.BlsAggregate.RISCV64
