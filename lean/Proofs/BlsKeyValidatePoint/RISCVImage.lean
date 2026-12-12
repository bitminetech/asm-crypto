import Models.BlsKeyValidatePointImage
import Proofs.BlsG1Decode.NativeLayout
import Proofs.X25519Invert.RISCV64Program
import Proofs.P256PointMul.Code
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsKeyValidatePointDecode

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blskeyvalidatepointDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blskeyvalidatepointDecodeStartsComplete]
  exact List.mem_range.mpr fits

open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.Keccak256 (decodeSequence instructionAt)

def wrapperFlow (offset : Nat) := do
  let op ← instructionAt (decodeSequence decodeChunk
    Crypto.X25519.Invert.RISCV64.Op.width 170 0 riscvInstructions) offset
  let flow ← Crypto.X25519.Invert.RISCV64.flow offset op
  pure (op.width, flow)

theorem wrapper_layout :
    BlsG1Decode.checkedLayout wrapperFlow 170 [(34, -10896), (72, -11392)] [136, 168] = true := by
  decide +kernel

#print axioms wrapper_sail_image
#print axioms wrapper_layout

end Crypto.BlsKeyValidatePoint.RISCV64
