import Proofs.BlsHashToG2.ARMSmall
import Proofs.BlsHashToG2.ARMArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)

theorem gate_fixed (s : Arm64.State) :
    (afterGate s).readReg64 .x19 = s.readReg64 .x19 ∧
    (afterGate s).readReg64 .x20 = s.readReg64 .x20 ∧
    (afterGate s).readReg64 .x21 = s.readReg64 .x21 ∧
    (afterGate s).readReg64 .x22 = s.readReg64 .x22 ∧
    (afterGate s).sp = s.sp := by
  simp (config := {decide := true}) [afterGate,State.readReg64,State.writeReg64,
    State.setPC,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write]

structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (a t : Arm64.State) : Prop where
  inputs : BlsHashToG2Point.ARM64.Stages.Inputs l.child msg dst t
  stack : t.sp = savedAt a.sp 288
  frame : Frame a.sp 3296 a.mem t.mem
  slot : t.readReg64 .x23 = l.work.base
  output : t.readReg64 .x22 = l.output

theorem Inputs.worker (p : Inputs l msg dst a) (h : CaptureFacts a s)
    (fits : l.fits) (e : Entered .point base (afterGate s) t) : Worker l msg dst a t := by
  obtain ⟨m,d,w,o,k⟩ := gate_fixed s
  have stack : t.sp = savedAt a.sp 288 := by
    exact e.stack.trans (k.trans h.stack)
  have f := saved_frame p.room h
  have frame : Frame a.sp 3296 a.mem t.mem := by
    rw [e.memory];exact f
  have c := p.contents.saved p.room p.msgAway p.dstAway frame
  have room := p.room.worker fits (by decide : 288 + 3008 ≤ 3296)
  have below := fun q hit => p.room.below (p := q) (by decide : 288 + 3008 ≤ 3296) hit
  rw [← stack] at room below
  have first : t.readReg64 .x0 = msg.region.base := e.first.trans (m.trans (h.savedMsg.trans p.message))
  have second : t.readReg64 .x1 = dst.region.base := e.second.trans (d.trans (h.savedDst.trans p.domain))
  have work := w.trans (h.work.trans p.work)
  have scratch : t.readReg64 .x2 = l.child.work.base := by
    change t.readReg64 .x2 = l.scratch.base + 8
    exact e.third.trans (congrArg (· + 8) work)
  have temp : t.readReg64 .x3 = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8 + 1416) work)
  exact ⟨⟨room,first,second,scratch,temp,
    fun q v => p.msgAway q ⟨v.1,below q v.2⟩,fun q v => p.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans (o.trans (h.point.trans p.point))⟩

#print axioms gate_fixed
#print axioms Inputs.worker

end Crypto.BlsHashToG2.ARM64.Stages
