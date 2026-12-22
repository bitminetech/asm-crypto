import Proofs.Secp256k1Sign.ARMResidue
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

theorem residue_replay {os base s b} (pc : s.pc = base + 0x38c#64)
    (code : (program os base ()).CodeLoaded s.mem) (h : ResidueInput s b) :
    LinkedExecution (program os base) s (decodedEvents residueCode s) (runDecoded residueCode s) := by
  have a := residue_head h
  have ok := block_checked os (off := 0x38c) (by decide +kernel) (residue_bytes os)
  have front := replay_piece ok pc code a.live
  have q : (runDecoded residueHead s).pc = base + 0x3d4#64 := by rw [a.pc,pc,BitVec.add_assoc];rfl
  have checked := block_checked os (off := 0x3d4) (by decide +kernel) (store_bytes os).2.2.2.1
  have live := (residue_effect h).live
  rw [residueCode,run_append] at live
  rw [residueCode,decodedEvents_append,run_append]
  exact front.append (replay_piece checked q (front.keeps_code code) live)

theorem residue_public {s t b c} (h : ResidueInput s b) (g : ResidueInput t c)
    (same : PublicRegisters [26] s t) :
    decodedEvents residueCode s = decodedEvents residueCode t := by
  have a := residue_head h
  have d := residue_head g
  have store := store_r_public (s := runDecoded residueHead s) (t := runDecoded residueHead t)
    (by rw [a.pc,d.pc,same.pc]) (by rw [a.stack,d.stack,same.stack]) (a.ptr h) (d.ptr g)
    (by rw [a.memory,a.stack];exact h.write) (by rw [d.memory,d.stack];exact g.write)
  rw [residueCode,decodedEvents_append _ _ s,decodedEvents_append _ _ t,store]
  apply congrArg (· ++ _)
  have f := fetch_public 712 same h.order.live g.order.live h.x g.x
  have x := (fetch_effect s 712 h.x).2.ready h.order
  have y := (fetch_effect t 712 g.x).2.ready g.order
  have r := reduction_public (f.2.restrict (selected := [26]) (by simp)) x y
  have u := (reduction_effect _ x).2
  have v := (reduction_effect _ y).2
  have eq := (pick_public (s := runDecoded reduction (runDecoded (fetchWords 712) s))
    (t := runDecoded reduction (runDecoded (fetchWords 712) t))
    (by rw [u.pc,v.pc,f.2.pc]) (by rw [u.stack,v.stack,f.2.stack])).1
  rw [residueHead,decodedEvents_append _ _ s,decodedEvents_append _ _ t,run_append,run_append,eq,
    decodedEvents_append _ _ s,decodedEvents_append _ _ t,f.1,r]

end Crypto.Secp256k1.Sign.ARM64
