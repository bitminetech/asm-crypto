import Models.X25519LadderImage
import Proofs.X25519Invert.X86Program
import Proofs.X25519Invert.RISCV64Program
import Proofs.Ed25519Freeze.X86Code

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.Keccak256 (instructionAt decodeSequence byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x0f, 0xba, 0xe8, 0x3e] then some ⟨.bit .bts .q (.reg .rax) (.imm 62), 5⟩
  else if bytes = #[0x49, 0xd3, 0xee] then some ⟨.shift .shr .q (.reg .r14) .cl, 3⟩
  else if bytes = #[0x48, 0xf7, 0xdb] then some ⟨.un .neg .q (.reg .rbx), 3⟩
  else if bytes = #[0x0f, 0x8d, 0xbe, 0xfd, 0xff, 0xff] then some ⟨.jcc .ge (-578#64), 6⟩
  else if bytes = #[0x4c, 0x0f, 0x42, 0xc0] then some ⟨.cmov .b .q .r8 (.reg .rax), 4⟩
  else if bytes = #[0x4c, 0x0f, 0x42, 0xc9] then some ⟨.cmov .b .q .r9 (.reg .rcx), 4⟩
  else if bytes = #[0x4c, 0x0f, 0x42, 0xd2] then some ⟨.cmov .b .q .r10 (.reg .rdx), 4⟩
  else if bytes = #[0x4c, 0x0f, 0x42, 0xde] then some ⟨.cmov .b .q .r11 (.reg .rsi), 4⟩
  else (Invert.X86_64.decodeChunk bytes).orElse (fun _ => Crypto.Ed25519.Freeze.X86_64.decodeChunk bytes)

def decoded := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

def targets : List (Nat × Int) := callSites.map fun (pc, routine) => (pc, routineOffset routine)

def flow (offset : Nat) (i : Instr) : Option Crypto.HMACSHA256.Flow :=
  match i.op with
  | .bit .btr .. | .bit .bts .. => some .next
  | _ => Crypto.Poly1305.X86_64.flow offset i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem exact_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len flow
      0 instructions targets 1101 = true := by
  decide +kernel

end Crypto.X25519.Ladder.X86_64

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.Keccak256 (instructionAt decodeSequence byteLength)
open Crypto.X25519.Invert.RISCV64 (Op flow)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x32, 0x01] then some (.shiftRight 5 5 19)
  else Invert.RISCV64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

def targets : List (Nat × Int) := callSites.map fun (pc, routine) => (pc, routineOffset routine)

set_option maxRecDepth 8192 in
theorem exact_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow 0 instructions targets 708 = true := by
  decide +kernel

end Crypto.X25519.Ladder.RISCV64
