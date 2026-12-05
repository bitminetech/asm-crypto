import Models.KzgFrInverseImage
import Proofs.X25519Invert.X86Program
import Proofs.KzgFrMul.X86Equal

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x79, 0xe4] then some ⟨.jcc .ns (-28#64), 2⟩
  else if bytes = #[0x79, 0xc1] then some ⟨.jcc .ns (-63#64), 2⟩
  else Crypto.X25519.Invert.X86_64.decodeChunk bytes

def decoded (image : List (Array UInt8)) :=
  decodeSequence decodeChunk Instr.len (byteLength image) 0 image

def inverseAt := instructionAt (decoded x86InverseInstructions)
def powerAt := instructionAt (decoded x86PowerInstructions)

private def powerOffset : Nat := (-x86MultiplyDelta).toNat
private def inverseOffset : Nat := (-x86PowerDelta).toNat + powerOffset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem inverse_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow inverseOffset
      x86InverseInstructions [(x86PowerCall, powerOffset)] 0x28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem power_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow powerOffset
      x86PowerInstructions [(x86SquareCall, 0), (x86MultiplyCall, 0)] 0x12d = true := by decide +kernel

end Crypto.Kzg.FrInverse.X86_64
