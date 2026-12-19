import Proofs.BlsHashToG2.RISCVEncPair
import Proofs.BlsHashToG2.RISCVSuccess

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

inductive Publish (l : Layout) (base : Address) :
    CPU → List (List Access) → CPU → Prop where
  | run {s u v w z t e f g j k}
      (x₀ : FieldHop l base 0 s e u)
      (x₁ : FieldHop l base 1 u f v)
      (y₀ : FieldHop l base 2 v g w)
      (y₁ : FieldHop l base 3 w j z)
      (ret : Replay base z k t) :
      Publish l base s (e ++ f ++ g ++ j ++ k) t

def publishBound := 4 * fieldBound + 16

theorem publish_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (stack : (a.reg 2) = (b.reg 2))
    (ga : EncSupply l base a) (gb : EncSupply l base b)
    (x : Writing l base a 0 116 s) (y : Writing l base b 0 116 t) :
    ∃ u v e, List.length e ≤ publishBound ∧
      Publish l base s e u ∧ Publish l base t e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨_,_,e0,n0,a0,b0,x,y⟩ := field_pair 0 p d stack ga gb x y
  obtain ⟨_,_,e1,n1,a1,b1,x,y⟩ := field_pair 1 p d stack ga gb x y
  obtain ⟨_,_,e2,n2,a2,b2,x,y⟩ := field_pair 2 p d stack ga gb x y
  obtain ⟨_,_,e3,n3,a3,b3,x,y⟩ := field_pair 3 p d stack ga gb x y
  obtain ⟨f,n,r,z,lhs,rhs⟩ := success_pair p d stack x y
  refine ⟨_,_,e0++e1++e2++e3++f,?_,.run a0 a1 a2 a3 r,.run b0 b1 b2 b3 z,lhs,rhs⟩
  simp only [List.length_append,publishBound]
  omega

#print axioms publish_pair

end Crypto.BlsHashToG2.RISCV64.Stages
