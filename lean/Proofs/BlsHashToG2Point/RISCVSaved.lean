import Proofs.BlsHashToG2Point.Whole
import Proofs.BlsHashToG2Point.RISCVHandoff

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

structure Inputs (l : Layout) (msg : Input l l.msg) (dst : Input l l.dst) (a : CPU) : Prop where
  room : Room l (a.reg 2) 3088
  message : a.reg 10 = msg.region.base
  domain : a.reg 11 = dst.region.base
  work : a.reg 12 = l.work.base
  point : a.reg 13 = l.point
  msgAway : msg.region.Disjoint (stackRegion (a.reg 2) 3088)
  dstAway : dst.region.Disjoint (stackRegion (a.reg 2) 3088)
  msgValue : msg.Encoded a.mem
  dstValue : dst.Encoded a.mem

variable {l : Layout} {a s t : CPU} {msg : Input l l.msg} {dst : Input l l.dst}

theorem saved_frame (room : Room l (a.reg 2) 3088) (h : Captured a s) :
    Footprint l (a.reg 2) 3088 a.mem s.mem .field0 := by
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p _ outside _
    have away := fun hit => outside (room.sub (by decide : 112 ≤ 3088) hit)
    have distance := caller_outside_delta _ (room.narrow (by decide : 112 ≤ 3088)).stack p away
    rw [h.memory]
    apply writeWords_outside
    exact Nat.le_trans (by decide : 8*13 ≤ 112) distance

theorem saved_inputs (params : Inputs l msg dst a) (h : Captured a s) :
    HeaderFacts l msg dst s (headerState s) := by
  have f := saved_frame params.room h
  have same {data : ByteArray} (x : Input l data) (sep : x.region.Disjoint (stackRegion (a.reg 2) 3088)) :
      Same a.mem s.mem x.region := by
    intro p hit
    exact f.frame p (fun w => x.separate p ⟨hit,w⟩) (fun q => sep p ⟨hit,q⟩) (by intro;contradiction)
  exact header_ready params.room.valid (h.msg.trans params.message) (h.dst.trans params.domain)
    (h.length.trans params.work) (h.work.trans params.work) (h.point.trans params.point)
    (msg.keep params.msgValue (same msg params.msgAway)) (dst.keep params.dstValue (same dst params.dstAway))

theorem through_header (params : Inputs l msg dst a) (h : Captured a s)
    (head : HeaderFacts l msg dst s t) :
    Footprint l (a.reg 2) 3088 a.mem t.mem .field0 := by
  rw [head.memory]
  exact (saved_frame params.room h).compose (.header params.room.valid _)

#print axioms saved_frame
#print axioms saved_inputs
#print axioms through_header

end Crypto.BlsHashToG2Point.RISCV64.Stages
