import Proofs.Secp256k1Sign.ARMCopyReplay
import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)

set_option maxRecDepth 40000
set_option maxHeartbeats 12500000

theorem copy_start_checked (os) :
    checkStraightLine (routineImage (instructions os)) 0x4c4 copyStart = true := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.ARM64
