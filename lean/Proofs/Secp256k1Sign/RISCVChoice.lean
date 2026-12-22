import Proofs.Secp256k1Sign.RISCVPack

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runOps

structure SelectionInput (s : CPU) (old nonce rr : Bool) : Prop where
  full : s.reg 20 = bit64 old
  valid : s.reg 22 = bit64 nonce
  prior : s.reg 23 = bit64 rr

structure SelectionResult (s t : CPU) (old fresh : Bool) : Prop where
  take : t.reg 22 = bit64 (fresh && !old)
  full : t.reg 20 = bit64 (old || (fresh && !old))
  ready : CopyReady t (fresh && !old)
  pc : t.pc = s.pc + 44#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem selection_effect {s old nonce rr} (h : SelectionInput s old nonce rr) :
    SelectionResult s (runOps selectCode s) old (nonce && rr && nonzero (scalarWords s)) := by
  let u := runOps (qualify false) s
  have q : Qualified s u false := qualify_effect false s
  have pickOK := pick_effect u old nonce rr (nonzero (scalarWords s)) (q.full.trans h.full)
    (q.nonce.trans h.valid) ((q.prior rfl).trans h.prior) q.flag
  rw [selectCode,run_append]
  change SelectionResult s (runOps pick u) old _
  refine ⟨pickOK.take,pickOK.full,⟨pickOK.count,pickOK.mask⟩,?_,
    pickOK.memory.trans q.memory,pickOK.stack.trans q.stack,
    pickOK.output.trans q.output,pickOK.counter.trans q.counter,pickOK.pool.trans q.pool⟩
  · rw [pickOK.pc,q.pc,BitVec.add_assoc];rfl

theorem Packed.selection {s t old nonce rr} (p : Packed s t) (h : SelectionInput s old nonce rr) :
    SelectionInput t old nonce rr :=
  ⟨p.winner.trans h.full,p.valid.trans h.valid,p.prior.trans h.prior⟩

end Crypto.Secp256k1.Sign.RISCV64
