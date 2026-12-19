import Proofs.BlsSign.RISCVSmall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (a t : CPU) : Prop where
  inputs : BlsHashToG2Point.RISCV64.Stages.Inputs l.child msg dst t
  stack : (t.reg 2) = savedAt (a.reg 2) 144
  frame : Frame (a.reg 2) 3232 a.mem t.mem
  slot : t.reg 21 = l.work.base
  output : t.reg 20 = l.output

theorem Decided.worker (p : Entry l msg dst base a) (d : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits)
    (e : Entered .point base (afterGate s) t) :
    Worker l msg dst a t ∧ Same s.mem t.mem (stackRegion (a.reg 2) 144) := by
  have h := d.frame.gate
  have f := h.data.frame
  have input := p.inputs
  have stack : (t.reg 2) = savedAt (a.reg 2) 144 := by
    exact e.stack.trans h.stack
  have frame : Frame (a.reg 2) 3232 a.mem t.mem := by
    rw [e.memory];exact f
  have c := input.contents.saved input.room input.msgAway input.dstAway frame
  have room := input.room.worker fits (by decide : 144 + 3088 ≤ 3232)
  have below := fun q hit => input.room.below (p := q) (by decide : 144 + 3088 ≤ 3232) hit
  rw [← stack] at room below
  have first : t.reg 10#5 = msg.region.base := e.first.trans h.message
  have second : t.reg 11#5 = dst.region.base := by
    refine e.second.trans ?_
    simp only [CallSite.second,d.next_pc p ok fits,p.literal,BitVec.add_assoc]
    rfl
  have work := h.work
  have scratch : t.reg 12 = l.child.work.base := by
    change t.reg 12 = l.scratch.base + 8 + 288
    exact e.third.trans (congrArg (fun v => v + 8 + 288) work)
  have temp : t.reg 13 = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8) work)
  refine ⟨⟨⟨room,first,second,scratch,temp,
    fun q v => input.msgAway q ⟨v.1,below q v.2⟩,fun q v => input.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans h.signature⟩,?_⟩
  rw [e.memory];exact fun _ _ => rfl

#print axioms Decided.worker

end Crypto.BlsSign.RISCV64.Stages
