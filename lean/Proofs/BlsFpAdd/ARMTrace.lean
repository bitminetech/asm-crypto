import Proofs.BlsFpAdd.ARMSerial
import Proofs.KzgFrSub.ARMTrace

namespace Crypto.BlsFpAdd.ARM64

open Crypto.Poly1305.ARM64 (Replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)

def program (base : BitVec 64) : Arm64.Program := routineImage arm64Instructions base

set_option maxRecDepth 8192 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (program base) s code eventsS outS)
    (walkT : Replay (program base) t code eventsT outT)
    (same : PublicRegisters (publicArgsFor 16 false) s t) : eventsS = eventsT :=
  trace_of_public_for walkS walkT same (by decide +kernel)

end Crypto.BlsFpAdd.ARM64
