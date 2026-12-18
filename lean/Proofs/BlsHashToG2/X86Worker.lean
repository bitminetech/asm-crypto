import Proofs.BlsHashToG2.X86Small
import Proofs.BlsHashToG2.X86Arrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem push_frame {site : CallSite} (e : Entered fast base site s t)
    (room : Space l (a.regs.get .rsp) 3064) (stack : s.regs.get .rsp = a.regs.get .rsp - 248#64)
    (q : Val) (away : ¬(stackRegion (a.regs.get .rsp) 3064).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  rw [e.memory,Crypto.X86_64.byteView_write64,stack]
  apply write64_cells_outside
  have bound := room.available
  have valid : (stackRegion (a.regs.get .rsp - 248#64) 8).Valid := by
    apply stackRegion_valid
    have h := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 248 (by omega)
    change (a.regs.get .rsp - 248#64).toNat + 248 = _ at h
    omega
  apply caller_outside_delta _ valid q
  exact fun hit => away (room.below (by decide : 248 + 8 ≤ 3064) hit)

theorem gate_fixed (s : Cpu) :
    (afterGate s).regs.get .rbx = s.regs.get .rbx ∧
    (afterGate s).regs.get .rbp = s.regs.get .rbp ∧
    (afterGate s).regs.get .r12 = s.regs.get .r12 ∧
    (afterGate s).regs.get .r13 = s.regs.get .r13 ∧
    (afterGate s).regs.get .rsp = (s.regs.get .rsp) := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

structure Worker (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (a t : Cpu) : Prop where
  inputs : BlsHashToG2Point.X86_64.Stages.Inputs l.child msg dst t
  stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 256
  frame : Frame (a.regs.get .rsp) 3064 (byteView a.mem) (byteView t.mem)
  slot : t.regs.get .r14 = l.work.base
  output : t.regs.get .r13 = l.output

theorem Inputs.worker (p : Inputs l msg dst a) (h : Captured a s)
    (fits : l.fits) (e : Entered fast base .point (afterGate s) t) : Worker l msg dst a t := by
  obtain ⟨m,d,w,o,k⟩ := gate_fixed s
  have stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 256 := by
    rw [e.stack,k,h.stack,BitVec.sub_sub];rfl
  have f := saved_frame p.room h
  have frame : Frame (a.regs.get .rsp) 3064 (byteView a.mem) (byteView t.mem) := by
    exact ⟨byte_retained _ _,fun q away => (push_frame e p.room (k.trans h.stack) q away).trans
      (f.outside q away)⟩
  have c := p.contents.saved p.room p.msgAway p.dstAway frame
  have room := p.room.worker fits (by decide : 256 + 2808 ≤ 3064)
  have below := fun q hit => p.room.below (p := q) (by decide : 256 + 2808 ≤ 3064) hit
  rw [← stack] at room below
  have first : t.regs.get .rdi = msg.region.base := e.first.trans (m.trans (h.savedMsg.trans p.message))
  have second : t.regs.get .rsi = dst.region.base := e.second.trans (d.trans (h.savedDst.trans p.domain))
  have work := w.trans (h.work.trans p.work)
  have scratch : t.regs.get .rdx = l.child.work.base := by
    change t.regs.get .rdx = l.scratch.base + 8
    exact e.third.trans (congrArg (· + 8) work)
  have temp : t.regs.get .rcx = l.child.point :=
    e.fourth.trans (congrArg (fun v => v + 8 + 1416) work)
  exact ⟨⟨room,first,second,scratch,temp,
    fun q v => p.msgAway q ⟨v.1,below q v.2⟩,fun q v => p.dstAway q ⟨v.1,below q v.2⟩,
    c.message,c.domain⟩,stack,frame,e.slot.trans (congrArg (· + 8) work),
    e.point.trans (o.trans (h.point.trans p.point))⟩

#print axioms push_frame
#print axioms gate_fixed
#print axioms Inputs.worker

end Crypto.BlsHashToG2.X86_64.Stages
