import Proofs.BlsHashToG2Point.Whole
import Proofs.BlsHashToG2Point.X86Handoff

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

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

structure Inputs (l : Layout) (msg : Input l l.msg) (dst : Input l l.dst) (a : Cpu) : Prop where
  room : Room l (a.regs.get .rsp) 2808
  message : a.regs.get .rdi = msg.region.base
  domain : a.regs.get .rsi = dst.region.base
  work : a.regs.get .rdx = l.work.base
  point : a.regs.get .rcx = l.point
  msgAway : msg.region.Disjoint (stackRegion (a.regs.get .rsp) 2808)
  dstAway : dst.region.Disjoint (stackRegion (a.regs.get .rsp) 2808)
  msgValue : msg.Encoded (byteView a.mem)
  dstValue : dst.Encoded (byteView a.mem)

variable {l : Layout} {a s t : Cpu} {msg : Input l l.msg} {dst : Input l l.dst}

theorem saved_frame (room : Room l (a.regs.get .rsp) 2808) (h : Captured a s) :
    Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0 := by
  refine ⟨?_,?_⟩

  · exact byte_retained _ _
  · intro p _ outside _
    have away := fun hit => outside (room.sub (by decide : 48 ≤ 2808) hit)
    have bound := caller_outside_delta _ (room.narrow (by decide : 48 ≤ 2808)).stack p away
    have cell := frame_saved_outside .entry a p bound
    rw [frame_saved_memory] at cell
    change some (none,s.mem.read p) = some (none,a.mem.read p)
    rw [h.memory,cell]

theorem saved_inputs (params : Inputs l msg dst a) (h : Captured a s) :
    HeaderFacts l msg dst s (headerState s) := by
  have f := saved_frame params.room h
  have same {data : ByteArray} (x : Input l data) (sep : x.region.Disjoint (stackRegion (a.regs.get .rsp) 2808)) :
      Same (byteView a.mem) (byteView s.mem) x.region := by
    intro p hit
    exact f.frame p (fun w => x.separate p ⟨hit,w⟩) (fun q => sep p ⟨hit,q⟩) (by intro;contradiction)
  exact header_ready params.room.valid (h.msg.trans params.message) (h.dst.trans params.domain)
    (h.length.trans params.work) (h.work.trans params.work) (h.point.trans params.point)
    (msg.keep params.msgValue (same msg params.msgAway)) (dst.keep params.dstValue (same dst params.dstAway))

theorem through_header (params : Inputs l msg dst a) (h : Captured a s)
    (head : HeaderFacts l msg dst s t) :
    Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView t.mem) .field0 := by
  rw [head.memory]
  exact (saved_frame params.room h).compose (.header params.room.valid _)

#print axioms saved_frame
#print axioms saved_inputs
#print axioms through_header

end Crypto.BlsHashToG2Point.X86_64.Stages
