import Models.BlsFpPowStandardImage
import Models.BlsFpPowStandardADXImage
import Proofs.BlsFpPow.X86Code

namespace Crypto.BlsFpPow.X86_64.Standard

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x0f, 0x88, 0xdd, 0x00, 0x00, 0x00] then some ⟨.jcc .s 221#64, 6⟩
  else Crypto.BlsFpPow.X86_64.decodeChunk bytes

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem decoded : (Crypto.BlsFpPow.Standard.x86Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem adx_decoded : (Crypto.BlsFpPow.Standard.x86ADXInstructions.mapM decodeChunk).isSome = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem checked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow
      (-Crypto.BlsFpPow.Standard.x86MulDelta).toNat Crypto.BlsFpPow.Standard.x86Instructions
      (Crypto.BlsFpPow.Standard.x86CallSites.map (fun site => (site, 0)))
      (Crypto.Keccak256.byteLength Crypto.BlsFpPow.Standard.x86Instructions - 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem adx_checked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow
      (-Crypto.BlsFpPow.Standard.x86ADXMulDelta).toNat Crypto.BlsFpPow.Standard.x86ADXInstructions
      (Crypto.BlsFpPow.Standard.x86ADXCallSites.map (fun site => (site, 0)))
      (Crypto.Keccak256.byteLength Crypto.BlsFpPow.Standard.x86ADXInstructions - 1) = true := by
  decide +kernel

end Crypto.BlsFpPow.X86_64.Standard
