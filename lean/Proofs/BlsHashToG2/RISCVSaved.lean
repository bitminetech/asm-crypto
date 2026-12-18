import Proofs.BlsHashToG2.Space
import Proofs.BlsHashToG2.RISCVGate
import Proofs.BlsHashToG2Point.RISCVSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.BlsHashToG2Point (Input)

structure Inputs (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst) (a : CPU) : Prop where
  room : Space l (a.reg 2) 3392
  message : a.reg 10 = msg.region.base
  domain : a.reg 11 = dst.region.base
  work : a.reg 12 = l.scratch.base
  point : a.reg 13 = l.output
  msgAway : msg.region.Disjoint (stackRegion (a.reg 2) 3392)
  dstAway : dst.region.Disjoint (stackRegion (a.reg 2) 3392)
  contents : Contents l msg dst a.mem

variable {l : Layout} {a s t : CPU} {msg : Input l.child l.msg} {dst : Input l.child l.dst}

theorem saved_frame (room : Space l (a.reg 2) 3392) (h : Captured a s) :
    Frame (a.reg 2) 3392 a.mem s.mem := by
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p outside
    have away := fun hit => outside (room.sub (by decide : 112 ≤ 3392) hit)
    have distance := caller_outside_delta _ (room.smaller (by decide : 112 ≤ 3392)) p away
    rw [h.memory]
    apply writeWords_outside
    exact Nat.le_trans (by decide : 8*13 ≤ 112) distance

theorem Inputs.after_capture (params : Inputs l msg dst a) (h : Captured a s) :
    Contents l msg dst s.mem :=
  params.contents.saved params.room params.msgAway params.dstAway (saved_frame params.room h)

theorem Inputs.comparison (params : Inputs l msg dst a) (h : Captured a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have r := params.after_capture h
  apply shorter params.room.valid
  · unfold capacity
    rw [h.work,params.work]
    exact r.capacity
  · unfold needed
    rw [h.savedMsg,params.message,h.savedDst,params.domain]
    exact r.needed

theorem Inputs.accept (params : Inputs l msg dst a) (h : Captured a s) (fits : l.fits) :
    (afterGate s).pc = a.pc + 58#64 := by
  have pass := mt (params.comparison h).mp (not_not.mpr fits)
  simp only [afterGate,if_neg pass,h.pc,BitVec.add_assoc]
  rfl

theorem Inputs.reject (params : Inputs l msg dst a) (h : Captured a s) (small : ¬l.fits) :
    (afterGate s).pc = a.pc + 218#64 := by
  have fail := (params.comparison h).mpr small
  simp only [afterGate,if_pos fail,h.pc,BitVec.add_assoc]
  rfl

#print axioms saved_frame
#print axioms Inputs.after_capture
#print axioms Inputs.comparison
#print axioms Inputs.accept
#print axioms Inputs.reject

end Crypto.BlsHashToG2.RISCV64.Stages
