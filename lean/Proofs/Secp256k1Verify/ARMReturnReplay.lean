import Proofs.Secp256k1Verify.ARMPublish

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

theorem opening_replay {base s} (c : Initial base s)
    (image : (program base ()).CodeLoaded s.mem) :
    LinkedExecution (program base) s (decodedEvents saveCode s) (framed s) := by
  have live := (framed_effect c).live.trans c.live
  obtain ⟨_,path⟩ := fragment_replay opening_checked (by rw [c.pc]; exact (BitVec.add_zero base).symm) image live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted opening_checked)

structure ReturnFrame (base : BitVec 64) (s u : State) : Prop where
  initial : Initial base s
  stack : u.sp = s.sp - 928#64
  platform : u.readReg64 .x18 = s.readReg64 .x18
  live : u.status = .Running
  kept : Spills (framed s).mem u.mem (s.sp - 96#64) (s.readReg64 .x3) 96
  image : (program base ()).CodeLoaded u.mem

structure StoreReady (base : BitVec 64) (s u : State) : Prop extends ReturnFrame base s u where
  pc : u.pc = base + 760#64
  out : u.readReg64 .x22 = s.readReg64 .x3
  write : u.mem.canWrite (u.readReg64 .x22) 8 = true

variable {base s u}

attribute [local irreducible] runDecoded decodedEvents

theorem ReturnFrame.restored (h : ReturnFrame base s u) : Restored s u (runDecoded closing u) :=
  restore_result h.initial h.stack h.live h.kept

theorem ReturnFrame.replay (h : ReturnFrame base s u) (pc : u.pc = base + 768#64) :
    LinkedExecution (program base) u (decodedEvents closing u) (runDecoded closing u) := by
  obtain ⟨_,path⟩ := fragment_replay closing_checked pc h.image h.restored.live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted closing_checked)

theorem StoreReady.done (h : StoreReady base s u) : Written u (runDecoded publish u) :=
  publish_effect h.live h.write

theorem StoreReady.replay (h : StoreReady base s u) :
    LinkedExecution (program base) u (decodedEvents publish u) (runDecoded publish u) := by
  obtain ⟨_,path⟩ := fragment_replay publish_checked h.pc h.image h.done.live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted publish_checked)

theorem StoreReady.after (h : StoreReady base s u) : ReturnFrame base s (runDecoded publish u) := by
  have p := h.replay
  have w := h.done
  refine ⟨h.initial,w.stack.trans h.stack,w.platform.trans h.platform,w.live, ?_,
    p.keeps_code h.image⟩
  rw [w.memory, h.out]
  exact h.kept.publish _

end Crypto.Secp256k1.Verify.ARM64
