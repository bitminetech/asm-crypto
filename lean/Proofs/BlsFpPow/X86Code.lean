import Models.BlsFpPowImage
import Proofs.X25519Invert.X86Program
import Proofs.KzgFrMul.X86Code

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (flow)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x79, 0xdf] then some ⟨.jcc .ns (-33#64), 2⟩
  else if bytes = #[0x78, 0x7b] then some ⟨.jcc .s 123#64, 2⟩
  else if bytes = #[0x79, 0x85] then some ⟨.jcc .ns (-123#64), 2⟩
  else (Crypto.X25519.Invert.X86_64.decodeChunk bytes).or
    (Crypto.Kzg.FrMul.X86_64.decodeChunk bytes)

theorem decoded : (x86Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel

theorem checked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len flow (-x86MulDelta).toNat
      x86Instructions (x86CallSites.map (fun site => (site, 0))) (byteLength x86Instructions - 1) = true := by
  decide +kernel

end Crypto.BlsFpPow.X86_64
