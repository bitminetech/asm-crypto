import Models.BlsAggregateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregate.X86_64

open Crypto.BlsAggregate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.HMACSHA256 (Flow)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x4d, 0x87, 0xfe] then some ⟨.xchg .q (.reg .r14) (.reg .r15), 3⟩
  else Crypto.P256.PointMul.X86_64.decodeChunk bytes

def flow (offset : Nat) (i : Instr) : Option Flow :=
  match i.op with
  | .xchg .q (.reg .r14) (.reg .r15) => some .next
  | _ => Crypto.AES128CTR.X86_64.flow offset i

theorem same_wrapper : x86ADXInstructions = x86Instructions ∧
    x86ADXUncompressDelta = x86UncompressDelta ∧ x86ADXAddDelta = x86AddDelta ∧
    x86ADXCalls = x86Calls ∧ x86ADXCompressDelta = x86CompressDelta ∧
    x86ADXOneDelta = x86OneDelta := by decide +kernel

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem layout :
    linkedLayout decodeChunk Instr.len flow
      0 x86Instructions [(365, x86UncompressDelta), (389, x86AddDelta),
        (414, x86CompressDelta)] 455 = true := by
  decide +kernel

def capture := span 0 13
def setup := span 13 83
def parseArgs := span 96 2
def parseCall := span 98 1
def gate := span 99 2
def addArgs := span 101 3
def addCall := span 104 1
def exchange := span 105 1
def iterate := span 106 3
def compressArgs := span 109 2
def compressCall := span 111 1
def success := span 112 2
def emptyList := span 114 2
def invalidSignature := span 116 1
def restore := span 117 8

theorem partition :
    span 0 125 =
      (capture ++ setup ++ parseArgs ++ parseCall ++ gate ++ addArgs ++ addCall ++
        exchange ++ iterate ++ compressArgs ++ compressCall ++ success ++ emptyList ++
        invalidSignature ++ restore) ∧ x86Calls = [365, 389, 414] := by decide +kernel

#print axioms same_wrapper
#print axioms layout
#print axioms partition

end Crypto.BlsAggregate.X86_64
