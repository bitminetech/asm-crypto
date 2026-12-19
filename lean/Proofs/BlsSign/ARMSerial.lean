import Proofs.BlsSign.ARMEncPair
import Proofs.BlsSign.ARMInvalid
import Proofs.BlsSign.ARMRejected
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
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

open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {c : Context} {g : Grant l.child c top}

structure Initial (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (g : Grant l.child c top) (a : State) : Prop where
  front : Front l msg dst base a
  setup : l.fits → Setup l msg dst base g a
  multiply : l.fits → MulSupply l base a
  encode : l.fits → EncSupply l base a

theorem Initial.entry (x : Initial l msg dst base g a) : Entry l msg dst base a :=
  x.front.entry

inductive Serial (base : Address) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    State → List InstructionObservation → State → Prop where
  | early {a s t e f} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (path : LinkedExecution (imageAt base) s f t) :
      Serial base g msg dst a (e ++ f) t
  | stop {a s t u e f i} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base g msg dst s f t) (point : View l a t)
      (path : LinkedExecution (imageAt base) t i u) :
      Serial base g msg dst a (e ++ f ++ i) u
  | success {a s t u v w z e f i j k m} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base g msg dst s f t) (point : View l a t)
      (branch : LinkedExecution (imageAt base) t i u) (ready : View l a u)
      (mul : MulHop base u j v) (product : View l a v)
      (enc : EncHop base v k w) (encoded : View l a w)
      (release : LinkedExecution (imageAt base) w m z) :
      Serial base g msg dst a (e ++ f ++ i ++ j ++ k ++ m) z

noncomputable def instructionBound (g : Grant l.child c top) :=
  150 + throughCost g + 2 + (7 + BlsG2Mul.ARM64.stepsBound) + (7 + compressBound) + 22

theorem serial_pair (x : Initial l msg dst base g a) (y : Initial l msg dst base g b)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr)
    (validity : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ u v e, List.length e ≤ instructionBound g ∧
      Serial base g msg dst a e u ∧ Serial base g msg dst b e v ∧
      Outcome l c.image.fast a u ∧ Outcome l c.image.fast b v := by
  have p := x.entry
  have q := y.entry
  obtain ⟨s,t,e,n,left,right,d,h⟩ := x.front.decided_pair y.front stack validity
  by_cases ok : accepted (inputKey l a) = true
  case neg =>
    have bad : accepted (inputKey l a) = false := Bool.eq_false_iff.mpr ok
    obtain ⟨_,_,f,k,i,j,r,z⟩ := d.invalid_pair (fast := c.image.fast) p q h bad (validity.symm.trans bad) stack link
    exact ⟨_,_,e++f,by rw [List.length_append];unfold instructionBound;omega,
      .early left d i,.early right h j,r,z⟩
  have ok' := validity.symm.trans ok
  by_cases fits : l.fits
  case neg =>
    obtain ⟨_,_,f,k,i,j,r,z⟩ := d.small_pair (fast := c.image.fast) p q h ok ok' fits stack link
    exact ⟨_,_,e++f,by rw [List.length_append];unfold instructionBound;omega,
      .early left d i,.early right h j,r,z⟩
  have pa := x.setup fits
  have pb := y.setup fits
  obtain ⟨_,_,f,k,i,j,r,z⟩ := through_pair p q d h ok ok'
    fits stack pa pb
  have hx := p.resumed fits d ok r
  have hy := q.resumed fits h ok' z
  cases value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST with
  | error err =>
    obtain ⟨path,len,u,v,a₁,b₁⟩ := failure_pair p q ok ok' fits value stack link hx hy
    exact ⟨_,_,e++f++path,by simp only [List.length_append,instructionBound];omega,
      .stop left d ok fits i hx.view u,.stop right h ok' fits j hy.view v,a₁,b₁⟩
  | ok result =>
    obtain ⟨path,len,u,v,a₁,b₁⟩ := advance_pair p q hx hy ok ok'
      (worker_ok hx.answer value).1 (worker_ok hy.answer value).1 stack
    obtain ⟨_,_,m,lm,am,bm,ax,bx⟩ := multiply_pair p q a₁ b₁ fits (x.multiply fits) (y.multiply fits) stack
    obtain ⟨_,_,w,lw,aw,bw,ay,by'⟩ := encode_pair p q ax bx fits (x.encode fits) (y.encode fits) stack
    obtain ⟨_,_,endPath,le,az,bz,lhs,rhs⟩ := ay.paired p q by' stack link
    refine ⟨_,_,e++f++path++m++w++endPath,?_,
      .success left d ok fits i hx.view u a₁.view am ax.view aw ay.view az,
      .success right h ok' fits j hy.view v b₁.view bm bx.view bw by'.view bz,lhs,rhs⟩
    simp only [List.length_append,instructionBound]
    omega

#print axioms Initial.entry
#print axioms serial_pair

end Crypto.BlsSign.ARM64.Stages
