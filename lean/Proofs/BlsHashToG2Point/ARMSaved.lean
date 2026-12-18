import Proofs.BlsHashToG2Point.Whole
import Proofs.BlsHashToG2Point.ARMHandoff

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

structure Inputs (l : Layout) (msg : Input l l.msg) (dst : Input l l.dst) (a : Arm64.State) : Prop where
  room : Room l (a.sp) 3008
  message : a.readReg64 .x0 = msg.region.base
  domain : a.readReg64 .x1 = dst.region.base
  work : a.readReg64 .x2 = l.work.base
  point : a.readReg64 .x3 = l.point
  msgAway : msg.region.Disjoint (stackRegion (a.sp) 3008)
  dstAway : dst.region.Disjoint (stackRegion (a.sp) 3008)
  msgValue : msg.Encoded a.mem
  dstValue : dst.Encoded a.mem

variable {l : Layout} {a s t : Arm64.State} {msg : Input l l.msg} {dst : Input l l.dst}

theorem saved_frame (room : Room l (a.sp) 3008) (h : CaptureFacts a s) :
    Footprint l (a.sp) 3008 a.mem s.mem .field0 := by
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p _ outside _
    have away := fun hit => outside (room.sub (by decide : 96 ≤ 3008) hit)
    have distance := caller_outside_delta _ (room.narrow (by decide : 96 ≤ 3008)).stack p away
    rw [h.memory]
    apply writeWords_outside
    exact distance

theorem saved_inputs (params : Inputs l msg dst a) (h : CaptureFacts a s) :
    HeaderFacts l msg dst s (headerState s) := by
  have f := saved_frame params.room h
  have same {data : ByteArray} (x : Input l data) (sep : x.region.Disjoint (stackRegion (a.sp) 3008)) :
      Same a.mem s.mem x.region := by
    intro p hit
    exact f.frame p (fun w => x.separate p ⟨hit,w⟩) (fun q => sep p ⟨hit,q⟩) (by intro;contradiction)
  exact header_ready params.room.valid (h.msg.trans params.message) (h.dst.trans params.domain)
    (h.length.trans params.work) (h.work.trans params.work) (h.point.trans params.point)
    (msg.keep params.msgValue (same msg params.msgAway)) (dst.keep params.dstValue (same dst params.dstAway))

theorem through_header (params : Inputs l msg dst a) (h : CaptureFacts a s)
    (head : HeaderFacts l msg dst s t) :
    Footprint l (a.sp) 3008 a.mem t.mem .field0 := by
  rw [head.memory]
  exact (saved_frame params.room h).compose (.header params.room.valid _)

#print axioms saved_frame
#print axioms saved_inputs
#print axioms through_header

end Crypto.BlsHashToG2Point.ARM64.Stages
