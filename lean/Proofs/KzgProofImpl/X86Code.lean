import Models.KzgProofImplImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ProofImpl.X86_64

open Crypto.Kzg.ProofImpl.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86

/-- The REX.W 3D id accumulator form of CMP sign-extends its imm32.
    Both loop latches use exactly 48 3d 00 10 00 00 (cmp rax, 4096). -/
def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x3d, 0, 0x10, 0, 0] then
    some ⟨.bin .cmp .q (.reg .rax) (.imm 4096#64), 6⟩
  else Crypto.P256.PointMul.X86_64.decodeChunk bytes

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def evaluateDelta (adx : Bool) := if adx then x86ADXEvaluateDelta else x86EvaluateDelta
def domainDelta (adx : Bool) := if adx then x86ADXDomainDelta else x86DomainDelta
def subDelta (adx : Bool) := if adx then x86ADXSubDelta else x86SubDelta
def batchDelta (adx : Bool) := if adx then x86ADXBatchDelta else x86BatchDelta
def quotientDelta (adx : Bool) := if adx then x86ADXQuotientDelta else x86QuotientDelta
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def lincombDelta (adx : Bool) := if adx then x86ADXLincombDelta else x86LincombDelta
def countDelta (adx : Bool) := if adx then x86ADXCountDelta else x86CountDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(55, evaluateDelta adx), (63, domainDelta adx), (100, subDelta adx), (129, subDelta adx), (175, batchDelta adx), (283, quotientDelta adx), (322, mulDelta adx), (413, lincombDelta adx)] 432 = true := by
  cases adx <;> decide +kernel

def setup := span false 0 18
def evaluateCall (adx : Bool) := span adx 18 1
def domainArgs := span false 19 1
def domainCall (adx : Bool) := span adx 20 1
def start := span false 21 1
def shiftArgs := span false 22 5
def shiftCall (adx : Bool) := span adx 27 1
def denArgs := span false 28 5
def denCall (adx : Bool) := span adx 33 1
def next := span false 34 5
def batchArgs (adx : Bool) := span adx 39 3
def batchCall (adx : Bool) := span adx 42 1
def rewind := span false 43 1
def probe := span false 44 15
def hitArgs := span false 59 8
def hitCall (adx : Bool) := span adx 67 1
def skip := span false 68 1
def scaleArgs := span false 69 5
def scaleCall (adx : Bool) := span adx 74 1
def advance := span false 75 5
def linearArgs := span false 80 15
def linearCall (adx : Bool) := span adx 95 1
def leave := span false 96 8

theorem partition (adx : Bool) :
    span adx 0 104 =
      (setup ++ evaluateCall adx ++ domainArgs ++ domainCall adx ++ start ++
        shiftArgs ++ shiftCall adx ++ denArgs ++ denCall adx ++ next ++
        batchArgs adx ++ batchCall adx ++ rewind ++ probe ++ hitArgs ++
        hitCall adx ++ skip ++ scaleArgs ++ scaleCall adx ++ advance ++
        linearArgs ++ linearCall adx ++ leave) ∧
    x86Calls = [55, 63, 100, 129, 175, 283, 322, 413] := by cases adx <;> decide +kernel

end Crypto.Kzg.ProofImpl.X86_64
