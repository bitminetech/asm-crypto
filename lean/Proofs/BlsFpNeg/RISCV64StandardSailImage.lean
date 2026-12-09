import Proofs.BlsFpNeg.RISCV64StandardGenericPath
import Proofs.RISCV64.Generated.SailBlsFpNegStandardDecode

namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checked_image :
    Crypto.P256.ModAdd.RISCV64.Linked.checkFragment
      Crypto.BlsFpNeg.StandardImage.riscvInstructions 0 genericCode = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem sail_image :
    Crypto.P256.ModAdd.RISCV64.Linked.CheckedSailImage
      Crypto.BlsFpNeg.StandardImage.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsfpnegstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsfpnegstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits
#print axioms checked_image
#print axioms sail_image
end Crypto.BlsFpNeg.RISCV64.Standard.Actual
