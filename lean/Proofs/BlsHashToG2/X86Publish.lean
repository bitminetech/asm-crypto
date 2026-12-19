import Proofs.BlsHashToG2.X86EncPair
import Proofs.BlsHashToG2.X86Success

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]

inductive Publish (l : Layout) (base : Address) (auth : Authority) :
    Cpu → List Event → Cpu → Prop where
  | run {s u v w z t e f g j k}
      (x₀ : FieldHop l base auth 0 s e u)
      (x₁ : FieldHop l base auth 1 u f v)
      (y₀ : FieldHop l base auth 2 v g w)
      (y₁ : FieldHop l base auth 3 w j z)
      (ret : LinkedReplay (profileWrapperFamily hasADX base) auth z k t) :
      Publish l base auth s (e ++ f ++ g ++ j ++ k) t

def publishBound := 4 * fieldBound + 9

theorem publish_pair (p : Entry l msg dst base hasADX ra a) (d : Entry l msg dst base hasADX rb b)
    (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (pa : Push ra a) (pb : Push rb b) (ga : EncSupply l base ra a) (gb : EncSupply l base rb b)
    (x : Writing l base a 0 202 s) (y : Writing l base b 0 202 t) :
    ∃ u v e, List.length e ≤ publishBound ∧
      Publish l base ra s e u ∧ Publish l base rb t e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨_,_,e0,n0,a0,b0,x,y⟩ := field_pair 0 p d stack pa pb ga gb x y
  obtain ⟨_,_,e1,n1,a1,b1,x,y⟩ := field_pair 1 p d stack pa pb ga gb x y
  obtain ⟨_,_,e2,n2,a2,b2,x,y⟩ := field_pair 2 p d stack pa pb ga gb x y
  obtain ⟨_,_,e3,n3,a3,b3,x,y⟩ := field_pair 3 p d stack pa pb ga gb x y
  obtain ⟨f,n,r,z,lhs,rhs⟩ := success_pair p d stack x y
  refine ⟨_,_,e0++e1++e2++e3++f,?_,.run a0 a1 a2 a3 r,.run b0 b1 b2 b3 z,lhs,rhs⟩
  simp only [List.length_append,publishBound]
  omega

#print axioms publish_pair

end Crypto.BlsHashToG2.X86_64.Stages
