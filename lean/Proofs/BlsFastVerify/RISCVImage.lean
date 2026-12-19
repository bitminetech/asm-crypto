import Models.BlsFastVerifyImage
import Proofs.P256PointMul.Code
import Proofs.AES128CTR.RISCV64Code
import Proofs.RISCV64.Generated.SailBlsFastVerifyDecode

set_option autoImplicit false
set_option maxRecDepth 47986
set_option maxHeartbeats 27999986

namespace Crypto.BlsFastVerify.RISCV64

open Crypto.BlsFastVerify.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.RISCV64.SailPort

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk riscvInstructions machine idx := by
  apply blsfastverifyDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsfastverifyDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [(52, riscvAggregateDelta),
   (66, riscvCompressDelta),
   (82, riscvCoreDelta)]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 114 = true := by decide +kernel

#print axioms decoded_official
#print axioms exact_calls
#print axioms layout

end Crypto.BlsFastVerify.RISCV64
