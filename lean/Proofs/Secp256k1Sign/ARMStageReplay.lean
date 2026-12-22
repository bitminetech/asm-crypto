import Proofs.Secp256k1Sign.ARMStage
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

theorem stage_replay {os base s} (pc : s.pc = base + 0x308#64)
    (code : (program os base ()).CodeLoaded s.mem) (h : Ready s) (v : Reads s.mem (s.sp + 88#64))
    (write : WriteBlock s.mem (s.sp + 488#64)) :
    LinkedExecution (program os base) s (decodedEvents stageCode s) (runDecoded stageCode s) := by
  have front := draw_replay pc code h v
  have a := draw_effect s h v
  have q : (runDecoded drawCode s).pc = base + 0x360#64 := by rw [a.pc,pc,BitVec.add_assoc];rfl
  have b := store_effect 488 (runDecoded drawCode s) (by rw [a.memory,a.stack];exact write)
  have checked := block_checked os (off := 0x360) (by decide +kernel) (store_bytes os).2.2.1
  rw [stageCode,decodedEvents_append,run_append]
  exact front.append (replay_piece checked q (front.keeps_code code) (b.live.trans a.live))

theorem stage_public {s t : State} (same : Crypto.AES128CTR.ARM64.PublicRegisters [26] s t)
    (a : Ready s) (b : Ready t) (v : Reads s.mem (s.sp + 88#64)) (w : Reads t.mem (t.sp + 88#64))
    (ws : WriteBlock s.mem (s.sp + 488#64)) (wt : WriteBlock t.mem (t.sp + 488#64)) :
    decodedEvents stageCode s = decodedEvents stageCode t := by
  have u := draw_effect s a v
  have z := draw_effect t b w
  have paired := draw_public .linux same a b v w
  have shape : span .linux 194 22 = drawCode := by
    simp only [nonce_input_bytes,drawCode,drawHead,nonce,List.append_assoc]
  rw [shape] at paired
  rw [stageCode,decodedEvents_append,decodedEvents_append,paired]
  exact congrArg (decodedEvents drawCode t ++ ·) (store_public 488 (s := runDecoded drawCode s) (t := runDecoded drawCode t) (by rw [u.pc,z.pc,same.pc]) (by rw [u.stack,z.stack,same.stack])
    (by rw [u.memory,u.stack];exact ws) (by rw [z.memory,z.stack];exact wt))

end Crypto.Secp256k1.Sign.ARM64
