import Proofs.SHA512Block.X86Code

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

private def immediateByteStore (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let rex ← if 0x40 ≤ first ∧ first ≤ 0x4f then pure (first - 0x40) else do
    guard (first = 0xc6)
    pure 0
  if 0x40 ≤ first ∧ first ≤ 0x4f then guard ((← byte bytes) = 0xc6)
  let f ← fields bytes rex
  guard (f.ext = 0)
  return .mov .b f.rm (.imm (← immediate bytes 1))

private def shortControl (bytes : Array UInt8) : Option Instr := do
  let (offset, width) ← (immediate bytes 1).run 1
  match (bytes[0]? : Option UInt8) with
  | some 0xeb => some ⟨.jmp (.rel offset), width⟩
  | some 0x73 => some ⟨.jcc .ae offset, width⟩
  | some 0x74 => some ⟨.jcc .e offset, width⟩
  | _ => none

def seedDecode (bytes : Array UInt8) : Option Instr := do
  if let some i := decodeChunk bytes then return i
  if let some i := shortControl bytes then return i
  if bytes = #[0x4c, 0x29, 0xe9] then return ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩
  if bytes = #[0x49, 0x0f, 0x42, 0xcc] then return ⟨.cmov .b .q .rcx (.reg .r12), 4⟩
  if bytes = #[0x49, 0x29, 0xcc] then return ⟨.bin .sub .q (.reg .r12) (.reg .rcx), 3⟩
  let (op, width) ← (immediateByteStore bytes).run 0
  return ⟨op, width⟩

def seedInstructionAt (image : List (Array UInt8)) :=
  instructionAt (decodeSequence seedDecode Instr.len (byteLength image) 0 image)

end Crypto.SHA512Block.X86_64
