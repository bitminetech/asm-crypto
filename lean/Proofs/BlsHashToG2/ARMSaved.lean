import Proofs.BlsHashToG2.Space
import Proofs.BlsHashToG2.ARMGate
import Proofs.BlsHashToG2Point.ARMSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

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

open Crypto.BlsHashToG2Point (Input)

structure Inputs (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst) (a : Arm64.State) : Prop where
  room : Space l (a.sp) 3296
  message : a.readReg64 .x0 = msg.region.base
  domain : a.readReg64 .x1 = dst.region.base
  work : a.readReg64 .x2 = l.scratch.base
  point : a.readReg64 .x3 = l.output
  msgAway : msg.region.Disjoint (stackRegion (a.sp) 3296)
  dstAway : dst.region.Disjoint (stackRegion (a.sp) 3296)
  contents : Contents l msg dst a.mem

variable {l : Layout} {a s t : Arm64.State} {msg : Input l.child l.msg} {dst : Input l.child l.dst}

theorem saved_frame (room : Space l (a.sp) 3296) (h : CaptureFacts a s) :
    Frame (a.sp) 3296 a.mem s.mem := by
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p outside
    have away := fun hit => outside (room.sub (by decide : 96 ≤ 3296) hit)
    have distance := caller_outside_delta _ (room.smaller (by decide : 96 ≤ 3296)) p away
    rw [h.memory]
    apply writeWords_outside
    exact distance

theorem Inputs.after_capture (params : Inputs l msg dst a) (h : CaptureFacts a s) :
    Contents l msg dst s.mem :=
  params.contents.saved params.room params.msgAway params.dstAway (saved_frame params.room h)

theorem Inputs.comparison (params : Inputs l msg dst a) (h : CaptureFacts a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have r := params.after_capture h
  apply shorter params.room.valid
  · unfold capacity
    rw [h.work,params.work]
    exact r.capacity
  · unfold needed
    rw [h.savedMsg,params.message,h.savedDst,params.domain]
    exact r.needed

theorem Inputs.accept (params : Inputs l msg dst a) (h : CaptureFacts a s) (fits : l.fits) :
    (afterGate s).pc = a.pc + 76#64 := by
  have pass := mt (params.comparison h).mp (not_not.mpr fits)
  simp only [afterGate,if_neg pass,h.pc,BitVec.add_assoc]
  rfl

theorem Inputs.reject (params : Inputs l msg dst a) (h : CaptureFacts a s) (small : ¬l.fits) :
    (afterGate s).pc = a.pc + 324#64 := by
  have fail := (params.comparison h).mpr small
  simp only [afterGate,if_pos fail,h.pc,BitVec.add_assoc]
  rfl

#print axioms saved_frame
#print axioms Inputs.after_capture
#print axioms Inputs.comparison
#print axioms Inputs.accept
#print axioms Inputs.reject

end Crypto.BlsHashToG2.ARM64.Stages
