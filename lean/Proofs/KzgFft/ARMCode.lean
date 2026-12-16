import Models.KzgFftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fft.ARM64

open Crypto.Kzg.Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

def flow (offset : Nat) (instr : Instr) : Option Crypto.HMACSHA256.Flow :=
  match instr with
  | .dataProc2 .W64 .LSRV .. | .dataProc2 .W64 .LSLV .. => some .next
  | _ => Crypto.Poly1305.ARM64.flow offset instr

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) flow
      0 arm64Instructions [(52, arm64ReversalDelta), (148, arm64MulDelta), (164, arm64SubDelta), (180, arm64AddDelta), (276, arm64AddDelta), (296, arm64MulDelta)] 364 = true := by
  decide +kernel

def setup := span 0 13
def reversalCall := span 13 1
def start := span 14 2
def stageGuard := span 16 1
def reset := span 17 1
def indices := span 18 12
def direction := span 30 1
def invertIndex := span 31 3
def productArgs := span 34 3
def productCall := span 37 1
def diffArgs := span 38 3
def diffCall := span 41 1
def sumArgs := span 42 3
def sumCall := span 45 1
def copy := span 46 7
def pairNext := span 53 3
def stageNext := span 56 3
def inverseGuard := span 59 1
def halfWrite := span 60 6
def doubleArgs := span 66 3
def doubleCall := span 69 1
def scaleStart := span 70 1
def scaleArgs := span 71 3
def scaleCall := span 74 1
def scaleCopy := span 75 5
def scaleNext := span 80 3
def leave := span 83 9

theorem partition :
    span 0 92 =
      (setup ++ reversalCall ++ start ++ stageGuard ++ reset ++
        indices ++ direction ++ invertIndex ++ productArgs ++ productCall ++
        diffArgs ++ diffCall ++ sumArgs ++ sumCall ++ copy ++
        pairNext ++ stageNext ++ inverseGuard ++ halfWrite ++ doubleArgs ++
        doubleCall ++ scaleStart ++ scaleArgs ++ scaleCall ++ scaleCopy ++
        scaleNext ++ leave) ∧
    arm64Calls = [52, 148, 164, 180, 276, 296] := by decide +kernel

end Crypto.Kzg.Fft.ARM64
