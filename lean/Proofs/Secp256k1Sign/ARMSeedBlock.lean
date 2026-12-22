import Proofs.Secp256k1Sign.ARMPad
import Proofs.Secp256k1Sign.ARMLiteral
import Proofs.Secp256k1Sign.ARMInit
import Proofs.Secp256k1Sign.ARMStore
import Proofs.Secp256k1Sign.ARMKeyCopy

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

def constantsCode :=
  ((((storeOne ++ loadLiteral .square) ++ loadLiteral .x) ++ loadLiteral .y) ++ loadLiteral .z) ++ initHeader

def seedBlock := (((storeWords 456 ++ seedPad) ++ SeedWrite.emit) ++ copyKey) ++ constantsCode

theorem seed_block_bytes (os) : span os 50 63 = seedBlock := by
  cases os <;> decide +kernel

theorem seed_block_replay {os base s} (pc : s.pc = base + 0xc8#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : (runDecoded seedBlock s).status = .Running) :
    LinkedExecution (program os base) s (decodedEvents seedBlock s) (runDecoded seedBlock s) := by
  exact replay_piece (block_checked os (off := 0xc8) (by decide +kernel) (seed_block_bytes os)) pc code live

end Crypto.Secp256k1.Sign.ARM64
