import Models.BlsMillerLoopImage
import Proofs.P256PointMul.Code
import Proofs.BlsMillerLoop.RISCVCode
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.BlsMillerLoop.Image
open Crypto.Poly1305 (linkedLayout)

open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op sailInstruction)
open Crypto.RISCV64.SailPort

def flow (offset : Nat) : Op → Option Crypto.HMACSHA256.Flow
  | .core op => Crypto.Poly1305.RISCV64.flow offset op
  | .branchNegative _ disp | .branchNonnegative _ disp => some (.branch ((offset : Int) + disp.toInt))
  | .shiftRight .. => some .next

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt sailInstruction decodeChunk riscvInstructions machine idx := by
  apply blsmillerloopDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsmillerloopDecodeStartsComplete]
  exact List.mem_range.mpr fits

def calls : List (Nat × Int) :=
  [(212, riscvSquareDelta),
   (262, riscvDoubleDelta),
   (276, riscvAddDelta),
   (288, riscvMulLineDelta)]

theorem exact_calls : calls.map Prod.fst = riscvCalls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 riscvInstructions calls 382 = true := by decide +kernel

#print axioms decoded_official
#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerLoop.RISCV64
