import Models.KzgVerifyImplImage
import Proofs.P256PointMul.Code
import Proofs.AES128CTR.RISCV64Code
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.KzgVerifyImpl.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.RISCV64.SailPort

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk riscvInstructions machine idx := by
  apply kzgverifyimplDecodeAtStarts machine profile idx
  rw [← Option.some.inj kzgverifyimplDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [(46, riscvNegDelta),
   (58, riscvCanonicalDelta),
   (144, riscvG1MulDelta),
   (158, riscvG1AddDelta),
   (258, riscvFp2NegDelta),
   (298, riscvNegDelta),
   (310, riscvCanonicalDelta),
   (414, riscvG2MulDelta),
   (428, riscvG2AddDelta),
   (446, riscvPairingDelta)]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 478 = true := by decide +kernel

#print axioms decoded_official
#print axioms exact_calls
#print axioms layout

end Crypto.Kzg.VerifyImpl.RISCV64
