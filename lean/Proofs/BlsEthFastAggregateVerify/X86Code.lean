import Models.BlsEthFastAggregateVerifyImage
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsXmd.X86Code

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9600000
namespace Crypto.BlsEthFastAggregateVerify.X86_64

open Crypto.BlsEthFastAggregateVerify.Image

open X86

/-- Decode the checked export, including the scratch capacity comparison. -/
def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if bytes = #[0x80,0x3a,0xc0] then
    return ⟨.bin .cmp .b (.mem {base := some .rdx}) (.imm 0xc0),3⟩
  if bytes = #[0x0f,0x94,0xc0] then return ⟨.setcc .e (.reg .rax),3⟩
  if bytes = #[0x0f,0xb6,0xc0] then return ⟨.movx .zero .d .b .rax (.reg .rax),3⟩
  if let some i := BlsG1Uncompress.X86_64.decodeChunk bytes then return i
  let i ← BlsXmd.X86_64.decodeAt ⟨0,bytes⟩ 0
  guard (i.len = bytes.size)
  return i

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def code (adx : Bool) : List Instr := (instructions adx).filterMap decodeChunk

theorem exact_code (adx : Bool) : (instructions adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code
end Crypto.BlsEthFastAggregateVerify.X86_64
