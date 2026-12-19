import Proofs.BlsSign.Space
import Proofs.BlsSign.ARMGate
import Proofs.BlsHashToG2Point.ARMSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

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

structure Inputs (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) (a : Arm64.State) : Prop where
  room : Space l (a.sp) 3136
  secret : a.readReg64 .x0 = l.key
  message : a.readReg64 .x1 = msg.region.base
  work : a.readReg64 .x2 = l.scratch.base
  point : a.readReg64 .x3 = l.output
  msgAway : msg.region.Disjoint (stackRegion (a.sp) 3136)
  dstAway : dst.region.Disjoint (stackRegion (a.sp) 3136)
  contents : Contents l msg dst a.mem

variable {l : Layout} {a s t : Arm64.State} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}

theorem saved_frame (room : Space l (a.sp) 3136) (h : CaptureFacts a s) :
    Frame (a.sp) 3136 a.mem s.mem := by
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p outside
    have away := fun hit => outside (room.sub (by decide : 96 ≤ 3136) hit)
    have distance := caller_outside_delta _ (room.smaller (by decide : 96 ≤ 3136)) p away
    rw [h.memory]
    apply writeWords_outside
    exact distance

theorem Inputs.after_capture (params : Inputs l msg dst a) (h : CaptureFacts a s) :
    Contents l msg dst s.mem :=
  params.contents.saved params.room params.msgAway params.dstAway (saved_frame params.room h)

#print axioms saved_frame
#print axioms Inputs.after_capture

end Crypto.BlsSign.ARM64.Stages
