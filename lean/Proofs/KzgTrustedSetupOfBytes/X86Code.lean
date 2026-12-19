import Models.KzgTrustedSetupOfBytesImage
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsXmd.X86Code

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9600000
namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64

open Crypto.KzgTrustedSetupOfBytes.Image

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if bytes = #[0x48,0xd1,0xe6] then return ⟨.shift .shl .q (.reg .rsi) (.imm8 1),3⟩
  if bytes = #[0x48,0x69,0xf6,0x90,0,0,0] then return ⟨.imulr .q .rsi (.reg .rsi) (some 144#64),7⟩
  if bytes = #[0x49,0x69,0xf7,0x90,0,0,0] then return ⟨.imulr .q .rsi (.reg .r15) (some 144#64),7⟩
  if bytes = #[0x49,0x69,0xf7,0x20,1,0,0] then return ⟨.imulr .q .rsi (.reg .r15) (some 288#64),7⟩
  if let some i := BlsG1Uncompress.X86_64.decodeChunk bytes then return i
  let i ← BlsXmd.X86_64.decodeAt ⟨0,bytes⟩ 0
  guard (i.len = bytes.size)
  return i

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def code (adx : Bool) : List Instr := (instructions adx).filterMap decodeChunk

theorem exact_code (adx : Bool) : (instructions adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code
end Crypto.Kzg.TrustedSetupOfBytes.X86_64
