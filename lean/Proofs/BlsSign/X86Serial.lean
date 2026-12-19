import Proofs.BlsSign.X86EncPair
import Proofs.BlsSign.X86Invalid
import Proofs.BlsSign.X86Rejected
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
variable {top : Address} {c : Context} {g : Grant l.child c top}

structure Initial (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (auth : Authority) (g : Grant l.child c top) (a : Cpu) : Prop where
  front : Front l msg dst base hasADX auth a
  setup : l.fits → Setup l msg dst base auth g a
  multiply : l.fits → MulSupply l base auth a
  encode : l.fits → EncSupply l base auth a

theorem Initial.entry (x : Initial l msg dst base auth g a) : Entry l msg dst base hasADX auth a :=
  x.front.entry

inductive Serial (base : Address) (auth : Authority) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    Cpu → List Event → Cpu → Prop where
  | early {a s t e f} (start : Choice base hasADX auth a e s) (parsed : Decided l msg base a s)
      (path : LinkedReplay (profileWrapperFamily hasADX base) auth s f t) :
      Serial base auth g msg dst a (e ++ f) t
  | stop {a s t u e f i} (start : Choice base hasADX auth a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base auth g msg dst s f t) (point : View l a t)
      (path : LinkedReplay (profileWrapperFamily hasADX base) auth t i u) :
      Serial base auth g msg dst a (e ++ f ++ i) u
  | success {a s t u v w z e f i j k m} (start : Choice base hasADX auth a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base auth g msg dst s f t) (point : View l a t)
      (branch : LinkedReplay (profileWrapperFamily hasADX base) auth t i u) (ready : View l a u)
      (mul : MulHop base auth u j v) (product : View l a v)
      (enc : EncHop base auth v k w) (encoded : View l a w)
      (release : LinkedReplay (profileWrapperFamily hasADX base) auth w m z) :
      Serial base auth g msg dst a (e ++ f ++ i ++ j ++ k ++ m) z

noncomputable def instructionBound (g : Grant l.child c top) :=
  150 + throughCost g + 2 + (7 + BlsG2Mul.Standard.X86_64.stepsBound) + (7 + compressBound) + 22

theorem serial_pair (x : Initial l msg dst base auth g a) (y : Initial l msg dst base auth g b)
    (stack : a.regs.get .rsp = b.regs.get .rsp)
    (validity : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ u v e, List.length e ≤ instructionBound g ∧
      Serial base auth g msg dst a e u ∧ Serial base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  have p := x.entry
  have q := y.entry
  obtain ⟨s,t,e,n,left,right,d,h⟩ := x.front.decided_pair y.front stack validity
  by_cases ok : accepted (inputKey l a) = true
  case neg =>
    have bad : accepted (inputKey l a) = false := Bool.eq_false_iff.mpr ok
    obtain ⟨_,_,f,k,i,j,r,z⟩ := d.invalid_pair p q h bad (validity.symm.trans bad) stack
    exact ⟨_,_,e++f,by rw [List.length_append];unfold instructionBound;omega,
      .early left d i,.early right h j,r,z⟩
  have ok' := validity.symm.trans ok
  by_cases fits : l.fits
  case neg =>
    obtain ⟨_,_,f,k,i,j,r,z⟩ := d.small_pair p q h ok ok' fits stack
    exact ⟨_,_,e++f,by rw [List.length_append];unfold instructionBound;omega,
      .early left d i,.early right h j,r,z⟩
  have pa := x.setup fits
  have pb := y.setup fits
  obtain ⟨_,_,f,k,i,j,r,z⟩ := through_pair p q d h ok ok'
    (congrArg (fun v => v.2.2.2.2.2) left.platform)
    (congrArg (fun v => v.2.2.2.2.2) right.platform)
    fits stack pa pb
  have hx := p.resumed fits d ok pa.canonical r
  have hy := q.resumed fits h ok' pb.canonical z
  cases value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST with
  | error err =>
    obtain ⟨path,len,u,v,a₁,b₁⟩ := failure_pair p q ok ok' fits value stack p.failed hx hy
    exact ⟨_,_,e++f++path,by simp only [List.length_append,instructionBound];omega,
      .stop left d ok fits i hx.view u,.stop right h ok' fits j hy.view v,a₁,b₁⟩
  | ok result =>
    obtain ⟨path,len,u,v,a₁,b₁⟩ := advance_pair p q hx hy ok ok'
      (worker_ok hx.answer value).1 (worker_ok hy.answer value).1
    obtain ⟨_,_,m,lm,am,bm,ax,bx⟩ := multiply_pair p q a₁ b₁ fits (x.multiply fits) (y.multiply fits) stack
    obtain ⟨_,_,w,lw,aw,bw,ay,by'⟩ := encode_pair p q ax bx fits (x.encode fits) (y.encode fits) stack
    obtain ⟨_,_,endPath,le,az,bz,lhs,rhs⟩ := ay.paired p q by' stack
    refine ⟨_,_,e++f++path++m++w++endPath,?_,
      .success left d ok fits i hx.view u a₁.view am ax.view aw ay.view az,
      .success right h ok' fits j hy.view v b₁.view bm bx.view bw by'.view bz,lhs,rhs⟩
    simp only [List.length_append,instructionBound]
    omega

#print axioms Initial.entry
#print axioms serial_pair

end Crypto.BlsSign.X86_64.Stages
