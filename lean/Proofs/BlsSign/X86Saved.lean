import Proofs.BlsSign.Space
import Proofs.BlsSign.X86Gate
import Proofs.BlsHashToG2Point.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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

structure Inputs (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) (a : Cpu) : Prop where
  room : Space l (a.regs.get .rsp) 2904
  secret : a.regs.get .rdi = l.key
  message : a.regs.get .rsi = msg.region.base
  work : a.regs.get .rdx = l.scratch.base
  point : a.regs.get .rcx = l.output
  msgAway : msg.region.Disjoint (stackRegion (a.regs.get .rsp) 2904)
  dstAway : dst.region.Disjoint (stackRegion (a.regs.get .rsp) 2904)
  contents : Contents l msg dst (byteView a.mem)

variable {l : Layout} {a s t : Cpu} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}

theorem saved_frame (room : Space l (a.regs.get .rsp) 2904) (h : Captured a s) :
    Frame (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem) := by
  refine ⟨?_,?_⟩

  · exact byte_retained _ _
  · intro p outside
    have away := fun hit => outside (room.sub (by decide : 48 ≤ 2904) hit)
    have bound := caller_outside_delta _ (room.smaller (by decide : 48 ≤ 2904)) p away
    have cell := frame_saved_outside .entry a p bound
    rw [frame_saved_memory] at cell
    change some (none,s.mem.read p) = some (none,a.mem.read p)
    rw [h.memory,cell]

theorem Inputs.after_capture (params : Inputs l msg dst a) (h : Captured a s) :
    Contents l msg dst (byteView s.mem) :=
  params.contents.saved params.room params.msgAway params.dstAway (saved_frame params.room h)

#print axioms saved_frame
#print axioms Inputs.after_capture

end Crypto.BlsSign.X86_64.Stages
