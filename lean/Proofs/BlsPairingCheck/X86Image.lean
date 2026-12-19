import Models.BlsPairingCheckImage
import Proofs.P256PointMul.Code
import Proofs.BlsMillerLoop.X86Image

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.BlsPairingCheck.Image
open Crypto.Poly1305 (linkedLayout)

open X86

/-- Additional forms in the affine slot calculation and boolean return. -/
def decodeChunk (bs : Array UInt8) : Option Instr :=
  if bs = #[0x49,0x69,0xdf,0x40,0x02,0x00,0x00] then some ⟨.imulr .q .rbx (.reg .r15) (some 576),7⟩
  else if bs = #[0x0f,0x94,0xc0] then some ⟨.setcc .e (.reg .rax),3⟩
  else if bs = #[0x0f,0xb6,0xc0] then some ⟨.movx .zero .d .b .rax (.reg .rax),3⟩
  else BlsMillerLoop.X86_64.decodeChunk bs

def calls : List (Nat × Int) :=
  [(747, x86G2AffineDelta),
   (762, x86G1AffineDelta),
   (823, x86MillerDelta),
   (842, x86ConjugateDelta),
   (865, x86MultiplyDelta),
   (938, x86FinalDelta)]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 1571 = true := by decide +kernel

def adx_calls : List (Nat × Int) :=
  [(747, x86ADXG2AffineDelta),
   (762, x86ADXG1AffineDelta),
   (823, x86ADXMillerDelta),
   (842, x86ADXConjugateDelta),
   (865, x86ADXMultiplyDelta),
   (938, x86ADXFinalDelta)]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 1571 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.BlsPairingCheck.X86_64
