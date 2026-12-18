import Proofs.BlsHashToG2.RISCVSmall
import Proofs.BlsHashToG2.RISCVArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)

theorem gate_fixed (s : CPU) :
    (afterGate s).reg 9 = s.reg 9 ∧
    (afterGate s).reg 18 = s.reg 18 ∧
    (afterGate s).reg 19 = s.reg 19 ∧
    (afterGate s).reg 20 = s.reg 20 ∧
    (afterGate s).reg 2 = (s.reg 2) := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (a t : CPU) : Prop where
  inputs : BlsHashToG2Point.RISCV64.Stages.Inputs l.child msg dst t
  stack : (t.reg 2) = savedAt (a.reg 2) 304
  frame : Frame (a.reg 2) 3392 a.mem t.mem
  slot : t.reg 21 = l.work.base
  output : t.reg 20 = l.output

theorem Inputs.worker (p : Inputs l msg dst a) (h : Captured a s)
    (fits : l.fits) (e : Entered .point base (afterGate s) t) : Worker l msg dst a t := by
  obtain ⟨m,d,w,o,k⟩ := gate_fixed s
  have stack : (t.reg 2) = savedAt (a.reg 2) 304 := by
    exact e.stack.trans (k.trans h.stack)
  have f := saved_frame p.room h
  have frame : Frame (a.reg 2) 3392 a.mem t.mem := by
    rw [e.memory];exact f
  have c := p.contents.saved p.room p.msgAway p.dstAway frame
  have room := p.room.worker fits (by decide : 304 + 3088 ≤ 3392)
  have below := fun q hit => p.room.below (p := q) (by decide : 304 + 3088 ≤ 3392) hit
  rw [← stack] at room below
  have first : t.reg 10 = msg.region.base := e.first.trans (m.trans (h.savedMsg.trans p.message))
  have second : t.reg 11 = dst.region.base := e.second.trans (d.trans (h.savedDst.trans p.domain))
  have work := w.trans (h.work.trans p.work)
  have scratch : t.reg 12 = l.child.work.base := by
    change t.reg 12 = l.scratch.base + 8
    exact e.third.trans (congrArg (· + 8) work)
  have temp : t.reg 13 = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8 + 1416) work)
  exact ⟨⟨room,first,second,scratch,temp,
    fun q v => p.msgAway q ⟨v.1,below q v.2⟩,fun q v => p.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans (o.trans (h.point.trans p.point))⟩

#print axioms gate_fixed
#print axioms Inputs.worker

end Crypto.BlsHashToG2.RISCV64.Stages
