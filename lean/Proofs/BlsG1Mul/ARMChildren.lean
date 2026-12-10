import Proofs.BlsG1Mul.ARMCalls
import Proofs.BlsG1Add.ARMSerial
import Proofs.BlsG1Double.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation)

theorem embed_add_family {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : Crypto.BlsG1Add.ARM64.FamilyPath (addBase base) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    have grant : Operation op := by
      cases form with
      | localStep allowed => exact .common (.localStep allowed)
      | call d => exact .common (.call d)
      | pure effect => exact .pure effect
    exact @LinkedExecution.step base before after op (.add image) obs grant live declared fetched ih

theorem double_serial {base : BitVec 64}
    (c : Crypto.BlsG1Double.ARM64.Invocation (doubleBase base)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧
      Crypto.BlsG1Double.ARM64.Transcript (doubleBase base) c.cpu out events ∧
      Crypto.BlsG1Double.ARM64.SerialResult c out := by
  obtain ⟨out, events, path, transcript, result⟩ := Crypto.BlsG1Double.ARM64.serial c
  exact ⟨out, events, embed_double path, transcript, result⟩

theorem add_serial {base : BitVec 64}
    (c : Crypto.BlsG1Add.ARM64.Invocation (addBase base)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧
      Crypto.BlsG1Add.ARM64.SerialTranscript (addBase base) c.cpu out events ∧
      Crypto.BlsG1Add.ARM64.SerialResult c out := by
  obtain ⟨out, events, path, transcript, result⟩ := Crypto.BlsG1Add.ARM64.serial c
  exact ⟨out, events, embed_add_family path, transcript, result⟩

#print axioms embed_add_family
#print axioms double_serial
#print axioms add_serial
end Crypto.BlsG1Mul.ARM64
