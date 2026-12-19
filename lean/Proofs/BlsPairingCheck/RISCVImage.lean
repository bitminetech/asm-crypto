import Models.BlsPairingCheckImage
import Proofs.P256PointMul.Code
import Proofs.AES128CTR.RISCV64Code
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.BlsPairingCheck.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.RISCV64.SailPort

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk riscvInstructions machine idx := by
  apply blspairingcheckDecodeAtStarts machine profile idx
  rw [← Option.some.inj blspairingcheckDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [(180, riscvG2AffineDelta),
   (190, riscvG1AffineDelta),
   (234, riscvMillerDelta),
   (246, riscvConjugateDelta),
   (260, riscvMultiplyDelta),
   (318, riscvFinalDelta)]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 436 = true := by decide +kernel

#print axioms decoded_official
#print axioms exact_calls
#print axioms layout

end Crypto.BlsPairingCheck.RISCV64
