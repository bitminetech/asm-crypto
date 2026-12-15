import Models.BlsKeyCacheFillImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.BlsKeyCacheFill.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(138, riscvValidateDelta)] 248 = true := by
  decide +kernel

def capture := span 0 21
def compareCount := span 21 1
def clipEnd := span 22 1
def checkEnd := span 23 1
def locate := span 24 10
def compareStart := span 34 4
def compareWord := span 38 8
def compareEnd := span 46 1
def validateArgs := span 47 2
def validateCall := span 49 1
def keyStart := span 50 4
def keyWord := span 54 6
def branch := span 60 1
def pointStart := span 61 3
def pointWord := span 64 6
def validEntry := span 70 3
def invalidEntry := span 73 2
def iterate := span 75 2
def restore := span 77 16

theorem partition :
    span 0 93 =
      (capture ++ compareCount ++ clipEnd ++ checkEnd ++ locate ++ compareStart ++
        compareWord ++ compareEnd ++ validateArgs ++ validateCall ++ keyStart ++
        keyWord ++ branch ++ pointStart ++ pointWord ++ validEntry ++ invalidEntry ++ iterate ++ restore) ∧
    riscvCalls = [138] := by decide +kernel

end Crypto.BlsKeyCacheFill.RISCV64
