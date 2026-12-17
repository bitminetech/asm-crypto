import Models.KzgFk20Image
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fk20.ARM64

open Crypto.Kzg.Fk20.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(64, arm64ExtendedDelta), (152, arm64LincombDelta), (296, arm64RootsDelta), (316, arm64FftDelta), (332, arm64ReversalDelta), (356, arm64CompressDelta)] 396 = true := by
  decide +kernel

def setup := span 0 16
def extendedCall := span 16 1
def shiftStart := span 17 3
def linearArgs := span 20 18
def linearCall := span 38 1
def linearNext := span 39 3
def padStart := span 42 1
def pad := span 43 24
def padNext := span 67 3
def rootsArgs := span 70 4
def rootsCall := span 74 1
def fftArgs := span 75 4
def fftCall := span 79 1
def reversalArgs := span 80 3
def reversalCall := span 83 1
def proofStart := span 84 1
def compressArgs := span 85 4
def compressCall := span 89 1
def compressNext := span 90 3
def leave := span 93 7

theorem partition :
    span 0 100 =
      (setup ++ extendedCall ++ shiftStart ++ linearArgs ++ linearCall ++
        linearNext ++ padStart ++ pad ++ padNext ++ rootsArgs ++
        rootsCall ++ fftArgs ++ fftCall ++ reversalArgs ++ reversalCall ++
        proofStart ++ compressArgs ++ compressCall ++ compressNext ++ leave) ∧
    arm64Calls = [64, 152, 296, 316, 332, 356] := by decide +kernel

end Crypto.Kzg.Fk20.ARM64
