import Proofs.BlsFp2MulStandard.ARMCode
import Proofs.BlsFp2Mul.ARMTrace

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.BlsFp2Mul.ARM64 (publicEntry checkPublic finalPublic check_append trace_checked)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def image (base : BitVec 64) : Arm64.Program :=
  Crypto.HMACSHA256.ARM64.programAt ⟨0, (Image.arm64Instructions.flatMap Array.toList).toArray⟩ base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem public_code : checkPublic publicEntry code = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem image_decodes : checkStraightLine image 0 code = true := by decide +kernel

theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (image base) s code eventsS outS)
    (walkT : Replay (image base) t code eventsT outT)
    (same : PublicRegisters publicEntry s t) : eventsS = eventsT :=
  trace_checked walkS walkT same public_code

#print axioms public_trace

end Crypto.BlsFp2MulStandard.ARM64
