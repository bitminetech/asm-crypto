import Proofs.Secp256k1Sign.ARMDigest
import Proofs.Secp256k1Sign.ARMPointArgs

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

open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)

attribute [local irreducible] runDecoded decodedEvents

open Crypto.AES128CTR.ARM64 (PublicRegisters)

theorem digest_public {s t : State} (same : PublicRegisters [20,26] s t)
    (a : DigestReady s) (b : DigestReady t) :
    decodedEvents digestCode s = decodedEvents digestCode t := by
  have input := input_public .hash (same.restrict (by simp [Source.index]))
    a.order.live b.order.live a.read b.read
  have eq : PublicRegisters [26] (loaded .hash s) (loaded .hash t) := by
    refine ⟨?_,same.stack,?_⟩
    · change s.pc + 24#64 = t.pc + 24#64
      rw [same.pc]
    · intro j hj
      simp at hj
      subst j
      have addr : loadAt s = loadAt t := same.values 26 (by simp)
      change loadAt (loaded .hash s) = loadAt (loaded .hash t)
      rw [loaded_order,loaded_order,addr]
  rw [digestCode,decodedEvents_append _ _ s,decodedEvents_append _ _ t,input,
    load_effect .hash s a.read,load_effect .hash t b.read,reduction_public eq (hash_loaded a) (hash_loaded b)]

theorem digest_replay {os base s} (pc : s.pc = base + 136#64)
    (code : (program os base ()).CodeLoaded s.mem) (h : DigestReady s) :
    LinkedExecution (program os base) s (decodedEvents digestCode s) (runDecoded digestCode s) :=
  replay_piece (block_checked os (off := 136) (by decide +kernel) (digest_bytes os))
    pc code (digest_effect h).live

theorem private_store_replay {os base s} (pc : s.pc = base + 124#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running)
    (write : WriteBlock s.mem (s.sp + 424#64)) :
    LinkedExecution (program os base) s (decodedEvents (storeWords 424) s) (runDecoded (storeWords 424) s) :=
  replay_piece (block_checked os (off := 124) (by decide +kernel) (store_bytes os).1)
    pc code ((store_effect 424 s write).live.trans live)

end Crypto.Secp256k1.Sign.ARM64
