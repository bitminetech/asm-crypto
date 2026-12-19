import Proofs.Secp256k1Sign.X86Pack

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runOps

structure SelectionInput (s : Cpu) (old nonce rr : Bool) : Prop where
  full : s.regs.get .r12 = bit64 old
  valid : s.regs.get .rbp = bit64 (nonce && rr)
  live : s.ms = none

structure SelectionResult (s t : Cpu) (old fresh : Bool) : Prop where
  take : t.regs.get .rbp = bit64 (fresh && !old)
  full : t.regs.get .r12 = bit64 (old || (fresh && !old))
  live : t.ms = none
  pc : t.rip = s.rip + 29#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

theorem selection_effect {s old nonce rr} (h : SelectionInput s old nonce rr) :
    SelectionResult s (runOps selectCode s) old (nonce && rr && nonzero (limbs s)) := by
  let u := runOps (qualify) s
  have q : Qualified s u (nonce && rr) := qualify_effect s h.live _ h.valid
  have pickOK := pick_effect u q.live old (nonce && rr && nonzero (limbs s))
    ((q.saved .r12 (by decide) (by decide) (by decide)).trans h.full) q.flag
  rw [selectCode,execute_append]
  change SelectionResult s (runOps pick u) old _
  refine ⟨pickOK.take,pickOK.full,pickOK.live,?_,
    pickOK.memory.trans q.memory,?_,
    ?_,?_,?_⟩
  · rw [pickOK.pc,q.pc,BitVec.add_assoc];rfl
  · exact (pickOK.saved .rsp (by decide) (by decide) (by decide)).trans
      (q.saved .rsp (by decide) (by decide) (by decide))
  · exact (pickOK.saved .r14 (by decide) (by decide) (by decide)).trans
      (q.saved .r14 (by decide) (by decide) (by decide))
  · exact (pickOK.saved .r13 (by decide) (by decide) (by decide)).trans
      (q.saved .r13 (by decide) (by decide) (by decide))
  · exact (pickOK.saved .r15 (by decide) (by decide) (by decide)).trans
      (q.saved .r15 (by decide) (by decide) (by decide))

theorem Packed.selection {s t old nonce rr} (p : Packed s t) (h : SelectionInput s old nonce rr) :
    SelectionInput t old nonce rr :=
  ⟨p.winner.trans h.full,p.valid.trans h.valid,p.live⟩

end Crypto.Secp256k1.Sign.X86_64
