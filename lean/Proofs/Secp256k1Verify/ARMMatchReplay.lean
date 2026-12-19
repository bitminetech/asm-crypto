import Proofs.Secp256k1Verify.ARMCheckX

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (Reads run_append)
open Sign.ARM64 (fetchWords reduction fetch_effect reduction_public fetch_public )


theorem CompareStart.replay {base s} (h : CompareStart base s) :
    LinkedExecution (program base) s (decodedEvents checkX s) (runDecoded checkX s) := by
  obtain ⟨_,path⟩ := fragment_replay compare_checked h.pc h.context.point.code h.checked.live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted compare_checked)

end Crypto.Secp256k1.Verify.ARM64
