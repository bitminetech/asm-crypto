import Proofs.BlsSign.ARMSmall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (a t : Arm64.State) : Prop where
  inputs : BlsHashToG2Point.ARM64.Stages.Inputs l.child msg dst t
  stack : t.sp = savedAt a.sp 128
  frame : Frame a.sp 3136 a.mem t.mem
  slot : t.readReg64 .x23 = l.work.base
  output : t.readReg64 .x22 = l.output

theorem Decided.worker (p : Entry l msg dst base a) (d : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits)
    (e : Entered .point base (afterGate s) t) :
    Worker l msg dst a t ∧ Same s.mem t.mem (stackRegion (a.sp) 128) := by
  have h := d.frame.gate
  have f := h.data.frame
  have input := p.inputs
  have stack : (t.sp) = savedAt (a.sp) 128 := by
    exact e.stack.trans h.stack
  have frame : Frame (a.sp) 3136 a.mem t.mem := by
    rw [e.memory];exact f
  have c := input.contents.saved input.room input.msgAway input.dstAway frame
  have room := input.room.worker fits (by decide : 128 + 3008 ≤ 3136)
  have below := fun q hit => input.room.below (p := q) (by decide : 128 + 3008 ≤ 3136) hit
  rw [← stack] at room below
  have first : t.readReg64 .x0 = msg.region.base := e.first.trans h.message
  have second : t.readReg64 .x1 = dst.region.base := by
    refine e.second.trans ?_
    simp only [CallSite.second,d.next_pc p ok fits,p.literal,BitVec.add_assoc]
    rfl
  have work := h.work
  have scratch : t.readReg64 .x2 = l.child.work.base := by
    change t.readReg64 .x2 = l.scratch.base + 8 + 288
    exact e.third.trans (congrArg (fun v => v + 8 + 288) work)
  have temp : t.readReg64 .x3 = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8) work)
  refine ⟨⟨⟨room,first,second,scratch,temp,
    fun q v => input.msgAway q ⟨v.1,below q v.2⟩,fun q v => input.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans h.signature⟩,?_⟩
  rw [e.memory];exact fun _ _ => rfl

#print axioms Decided.worker

end Crypto.BlsSign.ARM64.Stages
