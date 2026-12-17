import Models.BlsG2UncompressImage
import Models.BlsG2UncompressADXImage
import Proofs.BlsG1Uncompress.X86Code

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5200000
namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.BlsG1Uncompress.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then ADX.x86Instructions else x86Instructions

def code (adx : Bool) : List Instr := (instructions adx).filterMap decodeChunk

theorem exact_code (adx : Bool) : (instructions adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code
end Crypto.BlsG2Uncompress.X86_64
