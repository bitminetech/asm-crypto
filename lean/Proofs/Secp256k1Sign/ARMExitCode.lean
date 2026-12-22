import Proofs.Secp256k1Sign.ARMDispatch
import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 65000
set_option maxHeartbeats 42000000

theorem exhaustion_checked (os) :
    checkStraightLine (routineImage (instructions os)) 0x4f8 exhaustion = true := by
  cases os <;> decide +kernel

theorem recovery_checked (os) :
    checkStraightLine (routineImage (instructions os)) 0x500 recovery = true := by
  cases os <;> decide +kernel

theorem success_checked (os) :
    checkStraightLine (routineImage (instructions os)) 0x52c success = true := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.ARM64
