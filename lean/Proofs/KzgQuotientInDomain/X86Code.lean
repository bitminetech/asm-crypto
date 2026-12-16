import Models.KzgQuotientInDomainImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.QuotientInDomain.X86_64

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def domainDelta (adx : Bool) := if adx then x86ADXDomainDelta else x86DomainDelta
def subDelta (adx : Bool) := if adx then x86ADXSubDelta else x86SubDelta
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def batchDelta (adx : Bool) := if adx then x86ADXBatchDelta else x86BatchDelta
def addDelta (adx : Bool) := if adx then x86ADXAddDelta else x86AddDelta
def countDelta (adx : Bool) := if adx then x86ADXCountDelta else x86CountDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(39, domainDelta adx), (73, subDelta adx), (98, mulDelta adx), (143, batchDelta adx), (193, subDelta adx), (219, mulDelta adx), (250, mulDelta adx), (267, addDelta adx)] 350 = true := by
  cases adx <;> decide +kernel

def setup := span false 0 14
def domainCall (adx : Bool) := span adx 14 1
def start := span false 15 1
def subArgs := span false 16 5
def subCall (adx : Bool) := span adx 21 1
def mulArgs := span false 22 5
def mulCall (adx : Bool) := span adx 27 1
def next := span false 28 5
def batchArgs (adx : Bool) := span adx 33 3
def batchCall (adx : Bool) := span adx 36 1
def clear := span false 37 6
def diffArgs := span false 43 5
def diffCall (adx : Bool) := span adx 48 1
def scaleArgs := span false 49 5
def scaleCall (adx : Bool) := span adx 54 1
def weightArgs := span false 55 5
def weightCall (adx : Bool) := span adx 60 1
def addArgs := span false 61 3
def addCall (adx : Bool) := span adx 64 1
def copy := span false 65 8
def advance := span false 73 5
def finish := span false 78 9

theorem partition (adx : Bool) :
    span adx 0 87 =
      (setup ++ domainCall adx ++ start ++ subArgs ++ subCall adx ++
        mulArgs ++ mulCall adx ++ next ++ batchArgs adx ++ batchCall adx ++
        clear ++ diffArgs ++ diffCall adx ++ scaleArgs ++ scaleCall adx ++
        weightArgs ++ weightCall adx ++ addArgs ++ addCall adx ++ copy ++
        advance ++ finish) ∧
    x86Calls = [39, 73, 98, 143, 193, 219, 250, 267] := by cases adx <;> decide +kernel

end Crypto.Kzg.QuotientInDomain.X86_64
