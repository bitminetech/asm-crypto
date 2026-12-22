import Proofs.Secp256k1Sign.ARMExitCode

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

attribute [local irreducible] runDecoded decodedEvents

theorem dispatch_replay {os base s a} (h : AtExit a s) (pc : s.pc = base + 0x4f8#64)
    (code : (program os base ()).CodeLoaded s.mem) :
    LinkedExecution (program os base) s (decodedEvents (dispatch a) s) (runDecoded (dispatch a) s) := by
  have headLive : (runDecoded exhaustion s).status = .Running := by
    rw [exhaustion_effect s a.full h.selected]; exact h.writes.ready.live
  have front := replay_piece (exhaustion_checked os) pc code headLive
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := check_exit h full
    have v := recover_exit h full
    have p : (checked s).pc = base + 0x500#64 := by rw [u.pc,pc,BitVec.add_assoc]; rfl
    have mid := replay_piece (recovery_checked os) p (front.keeps_code code) v.writes.ready.live
    have both := front.append mid
    by_cases lt : a.x.toNat < order
    · have q : (recovered s).pc = base + 0x52c#64 := by rw [v.pc,if_pos lt,pc,BitVec.add_assoc]; rfl
      have last := replay_piece (success_checked os) q (both.keeps_code code) (success_effect _ v.writes).live
      simp only [if_pos lt,decodedEvents_append,run_append]
      exact both.append last
    · rw [if_neg lt,decodedEvents_append,run_append]
      exact both
  · rw [if_neg full]; exact front

theorem linked_exit_pair {os base s t a b} (hs : AtExit a s) (ht : AtExit b t)
    (ps : s.pc = base + 0x4f8#64) (pt : t.pc = base + 0x4f8#64)
    (ls : (program os base ()).CodeLoaded s.mem) (lt : (program os base ()).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26)
    (out : s.readReg64 .x21 = t.readReg64 .x21)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, LinkedExecution (program os base) s events (runDecoded (dispatch a) s) ∧
      LinkedExecution (program os base) t events (runDecoded (dispatch b) t) ∧
      Done a s (runDecoded (dispatch a) s) ∧ Done b t (runDecoded (dispatch b) t) := by
  have left := dispatch_replay hs ps ls
  have right := dispatch_replay ht pt lt
  rw [(dispatch_public hs ht (ps.trans pt.symm) sp pool out same).2] at left
  exact ⟨_,left,right,dispatch_effect hs,dispatch_effect ht⟩

end Crypto.Secp256k1.Sign.ARM64
