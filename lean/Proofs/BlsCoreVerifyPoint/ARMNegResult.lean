import Proofs.BlsCoreVerifyPoint.ARMNegNative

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

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Crypto.Kzg.G1Fft.ARM64.Session.Neg (Route Serial cost)
variable {e : List InstructionObservation} {i : Crypto.BlsG1Neg.ARM64Actual.Invocation base}

theorem NegAnswer.child (h : NegAnswer s t) (z : NegInput l msg base a s) :
    Child (stack a) 96 (l.slot .negative) (memory s) (memory t) := by
  refine ⟨by change 96 ≤ 3856;decide,h.access,?_⟩
  intro u away other
  apply h.outside u
  · change ¬(stackRegion (s.sp) 96).Contains u
    rw [z.arrived.landing.sp];exact away
  · rw [z.arrived.landing.actual.2];exact other

structure Negated (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s CallSite.hash.start
  ready : BlsCoreVerifyPoint.Prepared l (readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem NegInput.finish (p : Entry l msg dst base a) (z : NegInput l msg base a s) (h : NegAnswer s t) :
    Negated l msg base a t := by
  obtain ⟨back,pc⟩ := z.arrived.landing.resume h.returned
  have value := h.value
  rw [z.arrived.landing.actual.1,z.arrived.landing.actual.2] at value
  obtain ⟨trail,prepared⟩ := negate_decision p.inputs.space (by change 16 ≤ 112;decide)
    (h.child z) z.checked p.valid z.key value
  exact ⟨⟨back,pc,z.arrived.trail.trans trail⟩,prepared⟩

theorem negate_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : NegInput l msg base a s) (j : NegInput l msg base b t)
    (left : NegSite (negBase base) s) (rightSite : NegSite (negBase base) t)
    (same : (a.sp) = (b.sp)) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun (negBase base) s e u ∧
      NegRun (negBase base) t e v ∧ Negated l msg base a u ∧ Negated l msg base b v := by
  have x := h.arrived.landing
  have y := j.arrived.landing
  have eq : stack a = stack b := by simp only [stack,same]
  have src := x.actual.1.trans y.actual.1.symm
  have dst := x.actual.2.trans y.actual.2.symm
  have stk := x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm)
  obtain ⟨e,u,v,n,lft,rgt,lval,rval⟩ := neg_native (neg_call p h left) (neg_call q j rightSite)
    ⟨stk,src,dst,x.link.trans y.link.symm⟩
  exact ⟨e,u,v,n,lft,rgt,h.finish p lval,j.finish q rval⟩

#print axioms NegAnswer.child
#print axioms NegInput.finish
#print axioms negate_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
