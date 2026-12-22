import Proofs.Secp256k1Sign.ARMPack

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads run_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runDecoded

structure SelectionInput (s : State) (old nonce rr : Bool) : Prop where
  full : s.readReg64 .x23 = bit64 old
  valid : s.readReg64 .x22 = bit64 (nonce && rr)
  live : s.status = .Running

structure SelectionResult (s t : State) (old fresh : Bool) : Prop where
  take : t.readReg64 .x22 = bit64 (fresh && !old)
  full : t.readReg64 .x23 = bit64 (old || (fresh && !old))
  live : t.status = .Running
  pc : t.pc = s.pc + 28#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem selection_effect {s old nonce rr} (h : SelectionInput s old nonce rr) :
    SelectionResult s (runDecoded selectCode s) old (nonce && rr && nonzero (limbs s)) := by
  let u := runDecoded (qualify false) s
  have q : Qualified s u (nonce && rr) := qualify_effect false s _ h.valid
  have pickOK := pick_effect u old (nonce && rr && nonzero (limbs s))
    ((q.saved 23 (by decide) (by decide) (by decide) (by decide)).trans h.full) q.flag
  rw [selectCode,run_append]
  change SelectionResult s (runDecoded pick u) old _
  refine ⟨pickOK.take,pickOK.full,pickOK.live.trans (q.live.trans h.live),?_,
    pickOK.memory.trans q.memory,pickOK.stack.trans q.stack,
    ?_,?_,?_,?_⟩
  · rw [pickOK.pc,q.pc,BitVec.add_assoc];rfl
  · exact (pickOK.saved 21 (by decide) (by decide) (by decide) (by decide)).trans
      (q.saved 21 (by decide) (by decide) (by decide) (by decide))
  · exact (pickOK.saved 24 (by decide) (by decide) (by decide) (by decide)).trans
      (q.saved 24 (by decide) (by decide) (by decide) (by decide))
  · exact (pickOK.saved 26 (by decide) (by decide) (by decide) (by decide)).trans
      (q.saved 26 (by decide) (by decide) (by decide) (by decide))
  · exact (pickOK.saved 18 (by decide) (by decide) (by decide) (by decide)).trans
      (q.saved 18 (by decide) (by decide) (by decide) (by decide))

theorem Packed.selection {s t old nonce rr} (p : Packed s t) (h : SelectionInput s old nonce rr) :
    SelectionInput t old nonce rr :=
  ⟨p.winner.trans h.full,p.valid.trans h.valid,p.live⟩

end Crypto.Secp256k1.Sign.ARM64
