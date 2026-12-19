import Proofs.BlsSign.RISCVEncPair
import Proofs.BlsSign.RISCVInvalid
import Proofs.BlsSign.RISCVRejected
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Address} {c : Context} {g : Grant l.child c top}
variable {sc : BorrowScope}

structure Initial (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (sc : BorrowScope) (g : Grant l.child c top) (a : CPU) : Prop where
  front : Front l msg dst base a
  setup : l.fits → Setup l msg dst base sc g a
  multiply : l.fits → MulSupply l base a
  encode : l.fits → EncSupply l base a

theorem Initial.entry (x : Initial l msg dst base sc g a) : Entry l msg dst base a :=
  x.front.entry

inductive Serial (base : Address) (sc : BorrowScope) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    CPU → List (List Access) → CPU → Prop where
  | early {a s t e f} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (path : Replay base s f t) :
      Serial base sc g msg dst a (e ++ f) t
  | stop {a s t u e f i} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base sc g msg dst s f t) (point : View l a t)
      (path : Replay base t i u) :
      Serial base sc g msg dst a (e ++ f ++ i) u
  | success {a s t u v w z e f i j k m} (start : Choice base a e s) (parsed : Decided l msg base a s)
      (ok : accepted (inputKey l a) = true) (fits : l.fits) (hash : Through base sc g msg dst s f t) (point : View l a t)
      (branch : Replay base t i u) (ready : View l a u)
      (mul : MulHop base u j v) (product : View l a v)
      (enc : EncHop base v k w) (encoded : View l a w)
      (release : Replay base w m z) :
      Serial base sc g msg dst a (e ++ f ++ i ++ j ++ k ++ m) z

noncomputable def instructionBound (g : Grant l.child c top) :=
  150 + throughCost g + 2 + (7 + BlsG2Mul.Standard.RISCV64.stepsBound) + (7 + compressBound) + 22

theorem serial_pair (x : Initial l msg dst base sc g a) (y : Initial l msg dst base sc g b)
    (stack : a.reg 2 = b.reg 2)
    (validity : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ u v e, List.length e ≤ instructionBound g ∧
      Serial base sc g msg dst a e u ∧ Serial base sc g msg dst b e v ∧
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
    fits stack pa pb
  have hx := p.resumed fits d ok r
  have hy := q.resumed fits h ok' z
  cases value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST with
  | error err =>
    obtain ⟨path,len,u,v,a₁,b₁⟩ := failure_pair p q ok ok' fits value stack hx hy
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

end Crypto.BlsSign.RISCV64.Stages
