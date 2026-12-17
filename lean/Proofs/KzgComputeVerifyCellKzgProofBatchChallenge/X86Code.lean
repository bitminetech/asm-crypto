import Models.KzgComputeVerifyCellKzgProofBatchChallengeImage
import Proofs.P256PointMul.Code
import Proofs.BlsG1Decode.NativeLayout
import Proofs.KzgFk20.X86Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86

open Crypto.X86_64 (ByteReader byte fields immediate)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  guard ((← byte bytes) = 0x48)
  let opcode ← byte bytes
  if opcode = 0x05 then
    return .bin .add .q (.reg .rax) (.imm (← immediate bytes 4))
  let operands ← fields bytes 8
  match opcode with
  | 0x3b => return .bin .cmp .q (.reg operands.r) operands.rm
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Kzg.Fk20.X86_64.decodeChunk bytes then return i
  let (op, len) ← (extra bytes).run 0
  guard (len = bytes.size ∧ len ≤ 15)
  return ⟨op,len⟩

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem profiles : x86ShaInstructions = x86Instructions ∧
    x86ShaParseDelta = x86ParseDelta ∧
    x86ShaIndicesDelta = x86IndicesDelta ∧
    x86ShaValidateDelta = x86ValidateDelta ∧
    x86ShaHashDelta = x86HashDelta ∧
    x86ShaEncodeDelta = x86EncodeDelta ∧
    x86ShaCountDelta = x86CountDelta := by decide +kernel

def site (pc : Nat) : Option (Nat × Crypto.HMACSHA256.Flow) := do
  let op ← decodeAt pc
  return (Instr.len op, ← Crypto.AES128CTR.X86_64.flow pc op)

theorem layout :
    Crypto.BlsG1Decode.checkedLayout site (byteLength x86Instructions)
      [(x86ValidateCall, x86ValidateDelta), (x86IndicesCall, x86IndicesDelta), (x86ProofCall, x86ValidateDelta), (x86ParseCall, x86ParseDelta), (x86HashCall, x86HashDelta), (x86EncodeCall, x86EncodeDelta)]
      [504, 524, 544, 564, 584, 604] = true := by
  decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
