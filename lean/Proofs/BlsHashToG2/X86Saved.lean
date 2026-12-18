import Proofs.BlsHashToG2.Space
import Proofs.BlsHashToG2.X86Gate
import Proofs.BlsHashToG2Point.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
open Crypto.X86_64 (byteView_read64)
open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)

open Crypto.BlsHashToG2Point (Input)

structure Inputs (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst) (a : Cpu) : Prop where
  room : Space l (a.regs.get .rsp) 3064
  message : a.regs.get .rdi = msg.region.base
  domain : a.regs.get .rsi = dst.region.base
  work : a.regs.get .rdx = l.scratch.base
  point : a.regs.get .rcx = l.output
  msgAway : msg.region.Disjoint (stackRegion (a.regs.get .rsp) 3064)
  dstAway : dst.region.Disjoint (stackRegion (a.regs.get .rsp) 3064)
  contents : Contents l msg dst (byteView a.mem)

variable {l : Layout} {a s t : Cpu} {msg : Input l.child l.msg} {dst : Input l.child l.dst}

theorem saved_frame (room : Space l (a.regs.get .rsp) 3064) (h : Captured a s) :
    Frame (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem) := by
  refine ⟨?_,?_⟩

  · exact byte_retained _ _
  · intro p outside
    have away := fun hit => outside (room.sub (by decide : 48 ≤ 3064) hit)
    have bound := caller_outside_delta _ (room.smaller (by decide : 48 ≤ 3064)) p away
    have cell := frame_saved_outside .entry a p bound
    rw [frame_saved_memory] at cell
    change some (none,s.mem.read p) = some (none,a.mem.read p)
    rw [h.memory,cell]

theorem Inputs.after_capture (params : Inputs l msg dst a) (h : Captured a s) :
    Contents l msg dst (byteView s.mem) :=
  params.contents.saved params.room params.msgAway params.dstAway (saved_frame params.room h)

theorem Inputs.comparison (params : Inputs l msg dst a) (h : Captured a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have r := params.after_capture h
  apply shorter params.room.valid
  · unfold capacity
    rw [h.work,params.work,byteView_read64]
    exact r.capacity
  · unfold needed
    rw [h.savedMsg,params.message,h.savedDst,params.domain,byteView_read64,byteView_read64]
    exact r.needed

theorem Inputs.accept (params : Inputs l msg dst a) (h : Captured a s) (fits : l.fits) :
    (afterGate s).rip = a.rip + 53#64 := by
  have pass := mt (params.comparison h).mp (not_not.mpr fits)
  simp only [afterGate,if_neg pass,h.pc,BitVec.add_assoc]
  rfl

theorem Inputs.reject (params : Inputs l msg dst a) (h : Captured a s) (small : ¬l.fits) :
    (afterGate s).rip = a.rip + 309#64 := by
  have fail := (params.comparison h).mpr small
  simp only [afterGate,if_pos fail,h.pc,BitVec.add_assoc]
  rfl

#print axioms saved_frame
#print axioms Inputs.after_capture
#print axioms Inputs.comparison
#print axioms Inputs.accept
#print axioms Inputs.reject

end Crypto.BlsHashToG2.X86_64.Stages
