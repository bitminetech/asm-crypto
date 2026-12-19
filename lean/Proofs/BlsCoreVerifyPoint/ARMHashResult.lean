import Proofs.BlsCoreVerifyPoint.ARMExactSerial
import Proofs.BlsCoreVerifyPoint.ARMHashSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.ARM64.Stages (suffixBound serial_exact ExactState)

theorem hash_returns (z : Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx s t) : ReturnedTo s t :=
  ⟨z.returned,z.abi.stack,congrFun z.abi.nonvolatile 1,congrFun z.abi.nonvolatile 2,congrFun z.abi.nonvolatile 3,congrFun z.abi.nonvolatile 4,congrFun z.abi.nonvolatile 5,z.live⟩

structure Hashed (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s (Wrapper.statusOffset true)
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) (s.readReg64 .x0)
  precise : ExactState l.hash s
  failed : s.readReg64 .x0 ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem HashInput.finish (p : Entry l msg dst base a) (h : HashInput l msg base a s)
    (z : Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx s t) (ex : ExactState l.hash t) : Hashed l msg base a t := by
  have r := h.arrived.landing
  obtain ⟨regs,pos⟩ := r.resume (hash_returns z)
  have frame := z.frame

  rw [r.sp] at frame
  obtain ⟨trail,ready,failed⟩ := hash_decision p.inputs.space (by change 16 ≤ 112;decide)
    (by change 3008 ≤ 3856;decide : 3008 ≤ (stack a).depth) frame h.ready z.answer
  exact ⟨⟨regs,pos,h.arrived.trail.trans trail⟩,ready,z.answer,ex,failed⟩

noncomputable def hashCost (g : Grant l.hash ctx top) :=
  23 + g.plan.workerCost + suffixBound + 7

theorem hash_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : HashInput l msg base a s) (j : HashInput l msg base b t)
    (left : HashSite l msg dst (hashBase base) g s) (rightSite : HashSite l msg dst (hashBase base) g t) :
    ∃ e u v, List.length e ≤ hashCost g ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Serial (hashBase base) g msg dst s e u ∧ Crypto.BlsHashToG2Point.ARM64.Stages.Serial (hashBase base) g msg dst t e v ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx s u ∧ Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx t v ∧
      Hashed l msg base a u ∧ Hashed l msg base b v := by
  obtain ⟨u,v,e,n,x,y,i,k,hx,hy⟩ := serial_exact (h.initial p left) (j.initial q rightSite)
    (h.arrived.landing.link.trans j.arrived.landing.link.symm)
  exact ⟨e,u,v,n,x,y,i,k,h.finish p i hx,j.finish q k hy⟩

#print axioms hash_returns
#print axioms HashInput.finish
#print axioms hash_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
