import Models.KzgFrPowImage
import Proofs.KzgFrInverse.X86Code

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.FrPow.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x79, 0xa6] then some ⟨.jcc .ns (-90#64), 2⟩
  else Crypto.Kzg.FrInverse.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions

def powerAt := instructionAt decoded

theorem all_decoded : (x86Instructions.all fun bytes => (decodeChunk bytes).isSome) = true := by
  decide +kernel

def flow (offset : Nat) (i : Instr) : Option Crypto.HMACSHA256.Flow :=
  match i.op with
  | .vload .dqu .. | .vstore .dqu .. => some .next
  | _ => Crypto.Poly1305.X86_64.flow offset i

theorem power_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len flow (-x86MultiplyDelta).toNat
      x86Instructions [(x86SquareCall, 0), (x86MultiplyCall, 0)] 0x14a = true := by
  decide +kernel

end Crypto.Kzg.FrPow.X86_64
