import Proofs.BlsCoreVerifyPoint.RISCVNegNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsG2Uncompress.RISCV64 (poly_stable)

open Crypto.Kzg.G1Fft.RISCV64.Session.Neg (Route Serial cost)
variable {e : List (List Access)} {i : Crypto.BlsG1Neg.RISCV64Actual.Invocation base}

theorem NegAnswer.child (h : NegAnswer s t) (z : NegInput l msg base a s) :
    Child (stack a) 112 (l.slot .negative) (memory s) (memory t) := by
  refine ⟨by change 112 ≤ 3952;decide,h.access,?_⟩
  intro u away other
  apply h.outside u
  · change ¬(stackRegion (s.reg 2#5) 112).Contains u
    rw [z.arrived.landing.sp];exact away
  · rw [z.arrived.landing.actual.2];exact other

structure Negated (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  progress : Progress l msg base a s CallSite.hash.start
  ready : BlsCoreVerifyPoint.Prepared l (readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem NegInput.finish (p : Entry l msg dst base a) (z : NegInput l msg base a s) (h : NegAnswer s t) :
    Negated l msg base a t := by
  obtain ⟨back,pc⟩ := z.arrived.landing.resume h.returned
  have value := h.value
  rw [z.arrived.landing.actual.1,z.arrived.landing.actual.2] at value
  obtain ⟨trail,prepared⟩ := negate_decision p.inputs.space (by change 16 ≤ 128;decide)
    (h.child z) z.checked p.valid z.key value
  exact ⟨⟨back,pc,z.arrived.trail.trans trail⟩,prepared⟩

theorem negate_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : NegInput l msg base a s) (j : NegInput l msg base b t)
    (left : NegSite (negBase base) s) (rightSite : NegSite (negBase base) t)
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun (negBase base) s e u ∧
      NegRun (negBase base) t e v ∧ Negated l msg base a u ∧ Negated l msg base b v := by
  have x := h.arrived.landing
  have y := j.arrived.landing
  have eq : stack a = stack b := by simp only [stack,same]
  have src := x.actual.1.trans y.actual.1.symm
  have dst := x.actual.2.trans y.actual.2.symm
  have stk := x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm)
  obtain ⟨e,u,v,n,lft,rgt,lval,rval⟩ := neg_native (neg_call p h left) (neg_call q j rightSite)
    ⟨src,dst,stk,x.link.trans y.link.symm⟩
  exact ⟨e,u,v,n,lft,rgt,h.finish p lval,j.finish q rval⟩

#print axioms NegAnswer.child
#print axioms NegInput.finish
#print axioms negate_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
