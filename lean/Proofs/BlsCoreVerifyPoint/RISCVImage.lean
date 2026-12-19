import Models.BlsCoreVerifyPointImage
import Proofs.P256PointMul.Code
import Proofs.AES128CTR.RISCV64Code
import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsCoreVerifyPoint.RISCV64

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.RISCV64.SailPort

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk riscvInstructions machine idx := by
  apply blscoreverifypointDecodeAtStarts machine profile idx
  rw [← Option.some.inj blscoreverifypointDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [(48, riscvUncompressDelta),
   (60, riscvSubgroupDelta),
   (104, riscvNegDelta),
   (126, riscvHashDelta),
   (216, riscvPairingDelta)]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 248 = true := by decide +kernel

#print axioms decoded_official
#print axioms exact_calls
#print axioms layout

end Crypto.BlsCoreVerifyPoint.RISCV64
