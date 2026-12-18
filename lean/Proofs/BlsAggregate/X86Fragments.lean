import Proofs.BlsAggregate.X86Code
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.BlsAggregate.X86_64

open Crypto.BlsAggregate.Image

set_option maxRecDepth 28000
set_option maxHeartbeats 19000000

open X86
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (operationChecked)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def instructions := x86Instructions
def swap : Instr := ⟨.xchg .q (.reg .r14) (.reg .r15), 3⟩

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

theorem calls_exact :
    parseCall = [callAt 365 x86UncompressDelta] ∧
    addCall = [callAt 389 x86AddDelta] ∧
    compressCall = [callAt 414 x86CompressDelta] := by
  decide +kernel

theorem fragments :
    checkFragment 0 capture = true ∧
    checkFragment 40 setup = true ∧
    checkFragment 354 parseArgs = true ∧
    decodeAt 365 = some (callAt 365 x86UncompressDelta) ∧
    checkFragment 370 gate = true ∧
    checkFragment 375 addArgs = true ∧
    decodeAt 389 = some (callAt 389 x86AddDelta) ∧
    exchange = [swap] ∧
    decodeAt 394 = some swap ∧
    checkFragment 397 iterate = true ∧
    checkFragment 407 compressArgs = true ∧
    decodeAt 414 = some (callAt 414 x86CompressDelta) ∧
    checkFragment 419 success = true ∧
    checkFragment 426 emptyList = true ∧
    checkFragment 433 invalidSignature = true ∧
    checkFragment 438 restore = true := by
  decide +kernel

#print axioms calls_exact
#print axioms fragments

end Crypto.BlsAggregate.X86_64
