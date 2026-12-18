import Models.BlsMillerAddImage
import Proofs.P256PointMul.Code
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMillerAdd.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.X25519.Invert.RISCV64 (Op flow)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsmilleraddDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsmilleraddDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [ (46, riscvSquareDelta), (62, riscvMulDelta), (76, riscvMulDelta),
    (90, riscvSubDelta), (104, riscvMulDelta), (116, riscvSubDelta),
    (130, riscvMulDelta), (142, riscvMulDelta), (158, riscvMulDelta),
    (170, riscvSubDelta), (184, riscvScaleDelta), (196, riscvNegDelta),
    (212, riscvScaleDelta), (294, riscvG2AddDelta) ]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 328 = true := by
  decide +kernel

#print axioms wrapper_sail_image
#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerAdd.RISCV64
