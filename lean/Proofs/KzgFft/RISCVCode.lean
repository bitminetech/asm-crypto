import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Models.KzgFftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fft.RISCV64

open Crypto.Kzg.Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x5b, 0x01] then some (.core (.shiftRight 5 23 21))
  else if bytes = #[0x33, 0x13, 0x53, 0x01] then some (.shiftLeft 6 6 21)
  else if bytes = #[0xb3, 0x92, 0xc2, 0x01] then some (.shiftLeft 5 5 28)
  else if bytes = #[0x33, 0x13, 0x53, 0x00] then some (.shiftLeft 6 6 5)
  else (Crypto.P256.PointMul.RISCV64.decodeChunk bytes).map .core

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Op.flow
      0 riscvInstructions [(48, riscvReversalDelta), (132, riscvMulDelta), (150, riscvSubDelta), (164, riscvAddDelta), (250, riscvAddDelta), (266, riscvMulDelta)] 336 = true := by
  decide +kernel

def setup := span 0 20
def reversalCall := span 20 1
def start := span 21 2
def stageGuard := span 23 1
def reset := span 24 1
def indices := span 25 10
def direction := span 35 1
def invertIndex := span 36 3
def productArgs := span 39 5
def productCall := span 44 1
def diffArgs := span 45 5
def diffCall := span 50 1
def sumArgs := span 51 4
def sumCall := span 55 1
def copy := span 56 11
def pairNext := span 67 3
def stageNext := span 70 3
def inverseGuard := span 73 1
def halfWrite := span 74 8
def doubleArgs := span 82 3
def doubleCall := span 85 1
def scaleStart := span 86 1
def scaleArgs := span 87 4
def scaleCall := span 91 1
def scaleCopy := span 92 11
def scaleNext := span 103 2
def leave := span 105 16

theorem partition :
    span 0 121 =
      (setup ++ reversalCall ++ start ++ stageGuard ++ reset ++
        indices ++ direction ++ invertIndex ++ productArgs ++ productCall ++
        diffArgs ++ diffCall ++ sumArgs ++ sumCall ++ copy ++
        pairNext ++ stageNext ++ inverseGuard ++ halfWrite ++ doubleArgs ++
        doubleCall ++ scaleStart ++ scaleArgs ++ scaleCall ++ scaleCopy ++
        scaleNext ++ leave) ∧
    riscvCalls = [48, 132, 150, 164, 250, 266] := by decide +kernel

end Crypto.Kzg.Fft.RISCV64
