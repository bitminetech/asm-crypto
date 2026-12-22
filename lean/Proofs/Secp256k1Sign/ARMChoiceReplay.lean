import Proofs.Secp256k1Sign.ARMChoice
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

def packAndSelect := packCode ++ selectCode

theorem choice_replay {os base s old nonce rr} (h : SelectionInput s old nonce rr)
    (pc : s.pc = base + 0x490#64)
    (code : (program os base ()).CodeLoaded s.mem)
    (read : Reads s.mem (s.sp + 808#64)) (write : WriteBlock s.mem (s.sp + 744#64)) :
    LinkedExecution (program os base) s (decodedEvents packAndSelect s) (runDecoded packAndSelect s) := by
  have p := pack_effect s h.live read write
  have ok := block_checked os (off := 0x490) (by decide +kernel) (store_bytes os).2.2.2.2
  have front := replay_piece ok pc code p.live
  have next : (runDecoded packCode s).pc = base + 0x4a8#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have checked := block_checked os (off := 0x4a8) (by decide +kernel) (pick_bytes os).2
  have q := selection_effect (p.selection h)
  rw [packAndSelect,decodedEvents_append,run_append]
  exact front.append (replay_piece checked next (front.keeps_code code) q.live)

theorem choice_public {s t : State} (same : PublicRegisters [26] s t)
    (vs : s.status = .Running) (vt : t.status = .Running)
    (rs : Reads s.mem (s.sp + 808#64)) (rt : Reads t.mem (t.sp + 808#64))
    (ws : WriteBlock s.mem (s.sp + 744#64)) (wt : WriteBlock t.mem (t.sp + 744#64)) :
    decodedEvents packAndSelect s = decodedEvents packAndSelect t := by
  have p := pack_effect s vs rs ws
  have q := pack_effect t vt rt wt
  have pc := same.pc
  have sp := same.stack
  have hk := (pick_public (s := runDecoded packCode s) (t := runDecoded packCode t)
    (by rw [p.pc,q.pc,pc]) (by rw [p.stack,q.stack,sp])).2
  rw [packAndSelect,decodedEvents_append _ _ s,decodedEvents_append _ _ t]
  change _ ++ decodedEvents (qualify false ++ pick) _ = _ ++ decodedEvents (qualify false ++ pick) _
  rw [hk]
  apply congrArg (· ++ _)
  have f := (fetch_effect s 808 rs).2
  have g := (fetch_effect t 808 rt).2
  have pair := (fetch_public 808 same vs vt rs rt).1
  have store := store_public 744 (s := runDecoded (fetchWords 808) s) (t := runDecoded (fetchWords 808) t)
    (by rw [f.pc,g.pc,pc]) (by rw [f.stack,g.stack,sp])
    (by rw [f.stack,f.memory];exact ws) (by rw [g.stack,g.memory];exact wt)
  rw [packCode,decodedEvents_append _ _ s,decodedEvents_append _ _ t,pair,store]

end Crypto.Secp256k1.Sign.ARM64
