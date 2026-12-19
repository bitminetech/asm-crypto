import Proofs.BlsFastVerify.ARMLinked
import Proofs.BlsG2Uncompress.ARMPlatformPath

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64
open Crypto.BlsFastVerify.Image
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG2Uncompress.ARM64 (Platform keepsPlatform frame_checked fetched_checked)
open Crypto.ARM64.Linked (LinkedExecution)

theorem wrapper_certificate :
    (routineImage arm64Instructions 0#64).code.length = 4 * 36 ∧
      ∀ i : Fin 36, ((decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem wrapper_platform {base s t events} (walk : LinkedExecution (imageAt base) s events t) :
    Platform s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    cases routine
    exact RegisterFrame.trans (frame_checked _ _ (fetched_checked arm64Instructions base state.pc op 36
      wrapper_certificate.1 wrapper_certificate.2 declared)) later

#print axioms wrapper_certificate
#print axioms wrapper_platform

end Crypto.BlsFastVerify.ARM64
