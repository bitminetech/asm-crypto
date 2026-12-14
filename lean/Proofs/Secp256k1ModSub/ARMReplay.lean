import Proofs.ModularSub.ARMEffects
import Proofs.Ed25519ScalarAdd.ARMMemory
import Proofs.Ed25519ScalarAdd.ARMReplay
import Models.Secp256k1ModSubImage
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Secp256k1.ModSub.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay linear_pc)
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister preservesRegisters instruction_register_frame)

def program (base : BitVec 64) := routineImage instructions base

open Crypto.Ed25519.ScalarAdd.ARM64 (armInputs armModulus armFinish)
open Crypto.P256.ModSub.ARM64 (differences maskModulus corrections)

def body : List Arm64.Instr := armInputs ++ differences ++ armModulus ++ maskModulus ++ corrections

def code : List Arm64.Instr := body ++ armFinish

open Crypto.Ed25519.ScalarAdd.ARM64 (publicRegisters checkedStep paired_events)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem verified_code : code.length = 23 ∧ checkStraightLine program 0 code = true ∧
    code.all checkedStep = true := by decide +kernel

theorem actual_run (base : BitVec 64) (s : Arm64.State) (entry : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    ∃ events, Replay (program base) s code events (runDecoded code s) :=
  fragment_replay verified_code.2.1 (by simpa using entry) loaded done

theorem public_trace {base : BitVec 64} {s t : Arm64.State} {eventsA eventsB : List InstructionObservation}
    (a : Replay (program base) s code eventsA (runDecoded code s))
    (b : Replay (program base) t code eventsB (runDecoded code t))
    (same : PublicRegisters publicRegisters s t) : eventsA = eventsB :=
  paired_events a b same verified_code.2.2

end Crypto.Secp256k1.ModSub.ARM64
