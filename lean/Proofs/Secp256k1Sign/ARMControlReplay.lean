import Proofs.Secp256k1Sign.ARMControlCode

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

private theorem replay_piece {os base s off ops}
    (ok : checkStraightLine (routineImage (instructions os)) off ops = true)
    (pc : State.pc s = base + BitVec.ofNat 64 off)
    (code : (program os base ()).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (program os base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨_,path⟩ := fragment_replay ok pc code live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted ok)

theorem seedControl_replay {os base s} (pc : s.pc = base + 0x23c#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program os base) s (decodedEvents seedControl s) (runDecoded seedControl s) := by
  apply replay_piece (seedControl_checked os) pc code
  exact (header_effect s true).frame.live.trans live

theorem countControl_replay {os base s} (pc : s.pc = base + 0x2c4#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running)
    (n : Fin 17) (c : s.readReg64 .x24 = BitVec.ofNat 64 (n.val+1)) :
    LinkedExecution (program os base) s (decodedEvents countControl s) (runDecoded countControl s) := by
  apply replay_piece (countControl_checked os) pc code
  exact (count_effect s n c).frame.live.trans live

theorem retryControl_replay {os base s} (pc : s.pc = base + 0x4ec#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program os base) s (decodedEvents retryControl s) (runDecoded retryControl s) := by
  apply replay_piece (retryControl_checked os) pc code
  exact (header_effect s false).frame.live.trans live

end Crypto.Secp256k1.Sign.ARM64
