import Models.BlsMillerDoubleImage
import Proofs.P256PointMul.Code
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMillerDouble.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.X25519.Invert.RISCV64 (Op flow)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsmillerdoubleDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsmillerdoubleDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [ (36, riscvSquareDelta), (48, riscvSquareDelta), (60, riscvSquareDelta),
    (72, riscvAddDelta), (86, riscvAddDelta), (100, riscvMulDelta),
    (116, riscvAddDelta), (130, riscvSubDelta), (146, riscvMulDelta),
    (160, riscvScaleDelta), (172, riscvNegDelta), (188, riscvAddDelta),
    (204, riscvMulDelta), (220, riscvMulDelta), (236, riscvScaleDelta),
    (276, riscvSquareDelta), (290, riscvAddDelta), (302, riscvSquareDelta),
    (316, riscvSubDelta), (332, riscvSubDelta), (348, riscvAddDelta),
    (358, riscvSquareDelta), (374, riscvAddDelta), (386, riscvSubDelta),
    (400, riscvSubDelta), (416, riscvMulDelta), (432, riscvAddDelta),
    (448, riscvAddDelta), (464, riscvAddDelta), (480, riscvSubDelta) ]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 538 = true := by
  decide +kernel

#print axioms wrapper_sail_image
#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerDouble.RISCV64
