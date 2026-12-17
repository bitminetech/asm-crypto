import Proofs.KzgFk20.ARMReplay
import Proofs.BlsG1Uncompress.ARMPlatformScan
import Proofs.BlsG1Double.ARMPlatform
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.Kzg.Fk20.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.Kzg.Fk20.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private theorem main_platform :
    (routineImage arm64Instructions 0#64).code.length = 4 * 100 ∧
    ∀ i : Fin 100, ((Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel


theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    exact RegisterFrame.trans (frame_checked s op (fetched_checked arm64Instructions base s.pc op 100
        main_platform.1 main_platform.2 atPC)) ih

#print axioms path_platform

end Crypto.Kzg.Fk20.ARM64
