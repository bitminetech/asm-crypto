import Proofs.Keccak256.InstructionBytes

namespace Crypto.Poly1305

open Crypto.HMACSHA256 (Routine Flow checkedLayout)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

/-- Check that each routine decodes completely, each local branch lands
on an instruction, and each call names the recorded callee entry. -/
def linkedLayout {Instr : Type} (decode : Array UInt8 → Option Instr) (width : Instr → Nat)
    (flow : Nat → Instr → Option Flow) (offset : Nat) (bytes : List (Array UInt8))
    (calls : List (Nat × Int)) (ret : Nat) : Bool :=
  let image : Routine := ⟨offset, (bytes.flatMap Array.toList).toArray⟩
  let sites := decodeSequence decode width (byteLength bytes) 0 bytes
  checkedLayout image (fun pc => do
    let i ← instructionAt sites pc
    return (width i, ← flow (offset + pc) i)) calls ret

end Crypto.Poly1305
