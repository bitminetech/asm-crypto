import Proofs.BlsSign.X86Small
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (a t : Cpu) : Prop where
  inputs : BlsHashToG2Point.X86_64.Stages.Inputs l.child msg dst t
  stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 96
  frame : Frame (a.regs.get .rsp) 2904 (byteView a.mem) (byteView t.mem)
  slot : t.regs.get .r14 = l.work.base
  output : t.regs.get .r13 = l.output

theorem Decided.worker (p : Entry l msg dst base fast auth a) (d : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits)
    (e : Entered fast base .point (afterGate s) t) :
    Worker l msg dst a t ∧ Same (byteView s.mem) (byteView t.mem) (stackRegion (a.regs.get .rsp) 88) := by
  have h := d.frame.gate
  have f := h.data.frame
  have input := p.inputs
  have stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 96 := by
    rw [e.stack,h.stack,BitVec.sub_sub];rfl
  have frame : Frame (a.regs.get .rsp) 2904 (byteView a.mem) (byteView t.mem) := by
    exact ⟨byte_retained _ _,fun q away =>
      (push_frame e input.room h.stack q away).trans (f.outside q away)⟩
  have c := input.contents.saved input.room input.msgAway input.dstAway frame
  have room := input.room.worker fits (by decide : 96 + 2808 ≤ 2904)
  have below := fun q hit => input.room.below (p := q) (by decide : 96 + 2808 ≤ 2904) hit
  rw [← stack] at room below
  have first : t.regs.get .rdi = msg.region.base := e.first.trans h.message
  have second : t.regs.get .rsi = dst.region.base := by
    refine e.second.trans ?_
    simp only [CallSite.second,d.next_pc p ok fits,p.literal,BitVec.add_assoc]
    rfl
  have work := h.work
  have scratch : t.regs.get .rdx = l.child.work.base := by
    change t.regs.get .rdx = l.scratch.base + 8 + 288
    exact e.third.trans (congrArg (fun v => v + 8 + 288) work)
  have temp : t.regs.get .rcx = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8) work)
  refine ⟨⟨⟨room,first,second,scratch,temp,
    fun q v => input.msgAway q ⟨v.1,below q v.2⟩,fun q v => input.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans h.signature⟩,?_⟩
  exact push_keep (s := afterGate s) e input.room h.stack

#print axioms Decided.worker

end Crypto.BlsSign.X86_64.Stages
