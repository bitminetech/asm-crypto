import Proofs.BlsFp2Sgn0.X86Code

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.HMACSHA256.X86_64 (returnCode)

def firstCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86ADXCanonicalDelta - 33))), 5⟩
def secondCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86ADXCanonicalDelta - 112))), 5⟩

def program := beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ emit ++ returnCode 56 4

set_option maxRecDepth 13000 in
theorem exact_program : x86ADXInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFp2Sgn0.X86_64.ADX
