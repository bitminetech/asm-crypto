import Models.KzgQuotientInDomainImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.QuotientInDomain.ARM64

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(64, arm64DomainDelta), (84, arm64SubDelta), (100, arm64MulDelta), (128, arm64BatchDelta), (164, arm64SubDelta), (180, arm64MulDelta), (196, arm64MulDelta), (212, arm64AddDelta)] 284 = true := by
  decide +kernel

def setup := span 0 16
def domainCall := span 16 1
def start := span 17 1
def subArgs := span 18 3
def subCall := span 21 1
def mulArgs := span 22 3
def mulCall := span 25 1
def next := span 26 3
def batchArgs := span 29 3
def batchCall := span 32 1
def clear := span 33 4
def diffArgs := span 37 4
def diffCall := span 41 1
def scaleArgs := span 42 3
def scaleCall := span 45 1
def weightArgs := span 46 3
def weightCall := span 49 1
def addArgs := span 50 3
def addCall := span 53 1
def copy := span 54 6
def advance := span 60 3
def finish := span 63 9

theorem partition :
    span 0 72 =
      (setup ++ domainCall ++ start ++ subArgs ++ subCall ++
        mulArgs ++ mulCall ++ next ++ batchArgs ++ batchCall ++
        clear ++ diffArgs ++ diffCall ++ scaleArgs ++ scaleCall ++
        weightArgs ++ weightCall ++ addArgs ++ addCall ++ copy ++
        advance ++ finish) ∧
    arm64Calls = [64, 84, 100, 128, 164, 180, 196, 212] := by decide +kernel

end Crypto.Kzg.QuotientInDomain.ARM64
