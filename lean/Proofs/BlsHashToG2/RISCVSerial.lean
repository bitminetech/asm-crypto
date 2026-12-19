import Proofs.BlsHashToG2.RISCVPublish
import Proofs.BlsHashToG2.RISCVSmall

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller (Ready Run Install clip)
variable {sc : BorrowScope}

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Address} {c : Context} {g : Grant l.child c top}

/-- Only the capacity-success path needs child installations. -/
structure Initial (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (sc : BorrowScope) (g : Grant l.child c top) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  setup : l.fits → Setup l msg dst base sc g a
  scan : l.fits → ReadZ l a
  affine : l.fits → AffineSupply l base sc a
  fields : l.fits → EncSupply l base a

inductive Serial (base : Address) (sc : BorrowScope) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child l.dst) :
    CPU → List (List Access) → CPU → Prop where
  | short {a e t} (path : Replay base a e t) :
      Serial base sc g msg dst a e t
  | stop {a e s f t} (fits : l.fits) (hash : Through base sc g msg dst a e s)
      (view : View l a s)
      (path : Replay base s f t) :
      Serial base sc g msg dst a (e ++ f) t
  | success {a e s f t r u k v} (fits : l.fits) (hash : Through base sc g msg dst a e s)
      (view : View l a s)
      (scan : Replay base s f t)
      (affine : AffineHop l base sc t r u)
      (publish : Publish l base u k v) :
      Serial base sc g msg dst a (e ++ f ++ r ++ k) v

noncomputable def instructionBound (g : Grant l.child c top) :=
  throughCost g + 96 + (6 + BlsG2Affine.RISCV64.instructionBound) + publishBound

theorem serial_pair (x : Initial l msg dst base sc g a) (y : Initial l msg dst base sc g b)
    (stack : (a.reg 2) = (b.reg 2)) :
    ∃ u v e, List.length e ≤ instructionBound g ∧
      Serial base sc g msg dst a e u ∧ Serial base sc g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  have p := x.entry
  have d := y.entry
  by_cases fits : l.fits
  case neg =>
    obtain ⟨e,k,i,j,h,w⟩ := p.short_pair d fits stack
    exact ⟨_,_,e,by unfold instructionBound;omega,.short i,.short j,h,w⟩
  have pa := x.setup fits
  have pb := y.setup fits
  obtain ⟨s,t,e,k,i,j,r,z⟩ := through_pair p d fits stack pa pb
  have hx := p.resumed fits r
  have hy := d.resumed fits z
  cases ok : BlsHashToG2Point.reference l.msg l.dst with
  | error err =>
    obtain ⟨f,n,u,v,a₁,b₁⟩ := failure_pair p d fits ok stack hx hy
    exact ⟨_,_,e++f,by rw [List.length_append];unfold instructionBound;omega,
      .stop fits i hx.view u,.stop fits j hy.view v,a₁,b₁⟩
  | ok q =>
    obtain ⟨u,v,f,n,u₁,v₁,c₁,c₂⟩ := choice_pair p d hx hy ok (x.scan fits) (y.scan fits)
    cases finite : q.isInfinity with
    | true =>
      obtain ⟨z,len,r,s,lhs,rhs⟩ := infinity_pair p d fits finite stack c₁ c₂
      exact ⟨_,_,e++(f++z),by simp only [List.length_append,instructionBound];omega,
        .stop fits i hx.view (u₁.append r),.stop fits j hy.view (v₁.append s),lhs,rhs⟩
    | false =>
      obtain ⟨_,_,r,len,ac,bc,au,bu⟩ :=
        affine_pair p d fits finite stack (x.affine fits) (y.affine fits) c₁ c₂
      obtain ⟨_,_,z,size,ap,bp,lhs,rhs⟩ :=
        publish_pair p d stack (x.fields fits) (y.fields fits) au bu
      refine ⟨_,_,e++f++r++z,?_,.success fits i hx.view u₁ ac ap,.success fits j hy.view v₁ bc bp,lhs,rhs⟩
      simp only [List.length_append,instructionBound]
      omega

#print axioms serial_pair

end Crypto.BlsHashToG2.RISCV64.Stages
