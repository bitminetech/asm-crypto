import Proofs.BlsFpFromBytes64.ARMInvocation

namespace Crypto.BlsFpFromBytes64.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage)

def wrapperImage : Word → Arm64.Program := routineImage arm64Instructions

theorem wrapper_fragments :
    checkStraightLine wrapperImage 0 capture = true ∧
    checkStraightLine wrapperImage 40 loadInput = true ∧
    checkStraightLine wrapperImage 116 lowArguments = true ∧
    checkStraightLine wrapperImage 136 highArguments = true ∧
    checkStraightLine wrapperImage 152 addArguments = true ∧
    checkStraightLine wrapperImage 168 leave = true ∧
    decodeAt wrapperImage 132 = some lowCall ∧
    decodeAt wrapperImage 148 = some highCall ∧
    decodeAt wrapperImage 164 = some sumCall := by decide +kernel

end Crypto.BlsFpFromBytes64.ARM64
