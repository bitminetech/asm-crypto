import Models.BlsG2DecodeImage
import Proofs.BlsG1Decode.NativeLayout
import Proofs.X25519Invert.RISCV64Program
import Proofs.P256PointMul.Code
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG2DecodeDecode

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsg2decodeDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsg2decodeDecodeStartsComplete]
  exact List.mem_range.mpr fits

open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.Keccak256 (decodeSequence instructionAt)

def wrapperFlow (offset : Nat) := do
  let op ← instructionAt (decodeSequence decodeChunk
    Crypto.X25519.Invert.RISCV64.Op.width 144 0 riscvInstructions) offset
  let flow ← Crypto.X25519.Invert.RISCV64.flow offset op
  pure (op.width, flow)

theorem wrapper_layout :
    Crypto.BlsG1Decode.checkedLayout wrapperFlow 144 [(34, -560), (44, -1120)] [110, 142] = true := by
  decide +kernel

#print axioms wrapper_sail_image
#print axioms wrapper_layout

end Crypto.BlsG2Decode.RISCV64
