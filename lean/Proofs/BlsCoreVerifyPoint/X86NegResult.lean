import Proofs.BlsCoreVerifyPoint.X86NegNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

open Crypto.Kzg.G1Fft.X86_64.Session.Neg (Route Serial restrict cost)
variable {e : List Event} {i : Crypto.BlsG1Neg.X86Profiles.Caller fast base}

theorem NegAnswer.child (h : NegAnswer s t) (z : NegInput l msg fast base a s) :
    Child (stack a) 64 (l.slot .negative) (memory s) (memory t) := by
  refine ⟨by change 64 ≤ 3688;decide,h.access,?_⟩
  intro u away other
  apply h.outside u
  · change ¬(stackRegion (s.regs.get .rsp) 64).Contains u
    rw [z.arrived.landing.sp];exact away
  · rw [z.arrived.landing.actual.2];exact other

structure Negated (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s CallSite.hash.start
  ready : BlsCoreVerifyPoint.Prepared l (readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem NegInput.finish (p : Entry l msg dst base fast auth a) (z : NegInput l msg fast base a s) (h : NegAnswer s t) :
    Negated l msg base a t := by
  obtain ⟨back,pc⟩ := z.arrived.landing.resume h.returned
  have value := h.value
  rw [z.arrived.landing.actual.1,z.arrived.landing.actual.2] at value
  obtain ⟨trail,prepared⟩ := negate_decision p.inputs.space (by change 16 ≤ 72;decide)
    (h.child z) z.checked p.valid z.key value
  exact ⟨⟨back,pc,z.arrived.trail.trans trail⟩,prepared⟩

theorem negate_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (h : NegInput l msg fast base a s) (j : NegInput l msg fast base b t)
    (left : NegSite fast (negBase fast base) auth s) (rightSite : NegSite fast (negBase fast base) right t)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun fast (negBase fast base) auth s e u ∧
      NegRun fast (negBase fast base) right t e v ∧ Negated l msg base a u ∧ Negated l msg base b v := by
  have x := h.arrived.landing
  have y := j.arrived.landing
  have eq : stack a = stack b := by simp only [stack,same]
  have src := x.actual.1.trans y.actual.1.symm
  have dst := x.actual.2.trans y.actual.2.symm
  have stk := x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm)
  obtain ⟨e,u,v,n,lft,rgt,lval,rval⟩ := neg_native (neg_call p h left) (neg_call q j rightSite)
    ⟨src,dst,stk⟩
  exact ⟨e,u,v,n,lft,rgt,h.finish p lval,j.finish q rval⟩

#print axioms NegAnswer.child
#print axioms NegInput.finish
#print axioms negate_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
