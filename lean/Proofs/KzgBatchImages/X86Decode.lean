import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Code
import Proofs.AES128CTR.X86Code

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages.X86_64
open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  match ← byte bytes with
  | 0x48 =>
    match ← byte bytes with
    | 0x69 =>
      let f ← fields bytes 8
      return .imulr .q f.r f.rm (some (← immediate bytes 4))
    | 0x3d => return .bin .cmp .q (.reg .rax) (.imm (← immediate bytes 4))
    | 0xd1 =>
      guard ((← byte bytes) = 0xe6)
      return .shift .shl .q (.reg .rsi) (.imm8 1)
    | _ => failure
  | 0x0f =>
    guard ((← byte bytes) = 0x86)
    return .jcc .be (← immediate bytes 4)
  | 0xf3 =>
    let nextByte ← byte bytes
    if nextByte = 0xaa then return .repstrop .rep .stos .b
    guard (nextByte = 0x41)
    guard ((← byte bytes) = 0x0f)
    let opcode ← byte bytes
    let f ← fields bytes 1
    guard (f.ext = 0)
    let .mem ea := f.rm | failure
    match opcode with
    | 0x6f => return .vload .dqu .x0 ea
    | 0x7f => return .vstore .dqu ea .x0
    | _ => failure
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := ComputeVerifyCellKzgProofBatchChallenge.X86_64.decodeChunk bytes then return i
  let (op, len) ← (extra bytes).run 0
  guard (len = bytes.size ∧ len ≤ 15)
  return ⟨op, len⟩

def flow (pc : Nat) (i : Instr) : Option Crypto.HMACSHA256.Flow :=
  match i.op with
  | .vload .dqu .. | .vstore .dqu .. => some .next
  | _ => Crypto.AES128CTR.X86_64.flow pc i

end Crypto.Kzg.BatchImages.X86_64
