import Proofs.BlsSign.ARMChoice
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)

theorem Entry.back_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Exit fast a s) (y : Exit fast b t) (v : View l a s) (w : View l b t)
    (ps : s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (pt : t.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ e, List.length e ≤ 15 ∧ LinkedExecution (imageAt base) s e (returned s) ∧
      LinkedExecution (imageAt base) t e (returned t) := by
  have same : s.sp = t.sp := x.stack.trans
    ((congrArg (· - 128#64) stack).trans y.stack.symm)
  have i := Wrapper.release .ok x ps (p.image _ v)
  have j := Wrapper.release .ok y pt (q.image _ w)
  rw [ps,same,link] at i
  rw [pt] at j
  exact ⟨_,by change 8 ≤ 15;decide,i,j⟩

theorem Decided.invalid_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (bad : accepted (inputKey l a) = false) (bad' : accepted (inputKey l b) = false)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ u v e, List.length e ≤ 15 ∧ LinkedExecution (imageAt base) s e u ∧
      LinkedExecution (imageAt base) t e v ∧ Outcome l fast a u ∧ Outcome l fast b v := by
  obtain ⟨ps,x,z⟩ := h.reject (fast := fast) p bad
  obtain ⟨pt,y,r⟩ := k.reject (fast := fast) q bad'
  obtain ⟨e,n,i,j⟩ := p.back_pair q x y h.frame.view k.frame.view ps pt stack link
  exact ⟨_,_,e,n,i,j,x.outcome z,y.outcome r⟩

#print axioms Entry.back_pair
#print axioms Decided.invalid_pair

end Crypto.BlsSign.ARM64.Stages
