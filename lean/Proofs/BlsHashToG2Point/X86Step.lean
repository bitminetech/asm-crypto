import Proofs.BlsHashToG2Point.X86Supply
import Proofs.BlsHashToG2Point.Drive

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

inductive Path (l : Layout) (base top : BitVec 64) (auth : Authority) :
    Cpu → List Event → Cpu → Prop where
  | wrapper {s e t} (image : ReadyToBranch hasADX base auth s)
      (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Path l base top auth s e t
  | child {a i s e t} {active : 0 < Phase.remaining i}
      (entry : AtEntry l base top a i active s)
      (run : Service l ((site i active).target hasADX base) auth i s e t) : Path l base top auth s e t
  | append {s t u e f} (front : Path l base top auth s e t)
      (back : Path l base top auth t f u) : Path l base top auth s (e ++ f) u

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining} {b : Cpu}

theorem enter_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (active : 0 < i.remaining) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ 4 ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      AtEntry l base top a i active u ∧ AtEntry l base top b i active v := by
  have ps := left.pc
  have pt := right.pc
  rw [← site_position active] at ps pt
  have x := g.ready left.frame left.live
  have y := j.ready right.frame right.live
  obtain ⟨ev,p,q,n⟩ := invoke_paired (site i active) ps pt left.live right.live
    (left.stack.trans right.stack.symm) x.loaded y.loaded x.code y.code
    ((g.push left).invoke _ ps left.live x.code) ((j.push right).invoke _ pt right.live y.code)
  exact ⟨_,_,ev,n,.wrapper x p,.wrapper y q,left.entry active g.room (g.target _) p,
    right.entry active j.room (j.target _) q⟩

theorem run_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (x : AtEntry l base top a i active s) (y : AtEntry l base top b i active t) :
    ∃ u v e, List.length e ≤ callBound i ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      AtReturn l base top a i active u ∧ AtReturn l base top b i active v := by
  obtain ⟨u,v,ev,n,p,q⟩ := Request.pair (g.request x) (j.request y)
    (x.stack.trans y.stack.symm) (x.link.trans y.link.symm)
  exact ⟨u,v,ev,n,.child x p.path,.child y q.path,x.finish g.room p,y.finish j.room q⟩

theorem resume_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (left : AtReturn l base top a i active s) (right : AtReturn l base top b i active t) :
    ∃ u v e, List.length e ≤ 2 ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v := by
  have x := g.ready left.frame left.live
  have y := j.ready right.frame right.live
  obtain ⟨u,v,ev,n,p,q⟩ := continue_pair active x y left.pc right.pc left.test right.test
  exact ⟨u,v,ev,n,.wrapper x p.replay,.wrapper y q.replay,left.next p,right.next q⟩

def largestCall := max (max (callBound .field0) (callBound .swu0))
  (max (callBound .iso0) (max (callBound .add) (callBound .clear)))

theorem call_limit (i : Phase) : callBound i ≤ largestCall := by
  have f : callBound .field0 ≤ largestCall := Nat.le_trans (le_max_left _ _) (le_max_left _ _)
  have s : callBound .swu0 ≤ largestCall := Nat.le_trans (le_max_right _ _) (le_max_left _ _)
  have r : max (callBound .iso0) (max (callBound .add) (callBound .clear)) ≤ largestCall := le_max_right _ _
  have m : callBound .iso0 ≤ largestCall := Nat.le_trans (le_max_left _ _) r
  have u := Nat.le_trans (le_max_right _ _) r
  have d : callBound .add ≤ largestCall := Nat.le_trans (le_max_left _ _) u
  have c : callBound .clear ≤ largestCall := Nat.le_trans (le_max_right _ _) u
  cases i
  · exact f
  · exact f
  · exact f
  · exact f
  · exact s
  · exact s
  · exact m
  · exact m
  · exact d
  · exact c
  · exact c
  · exact c

def stepLimit := 4 + largestCall + 2

theorem step_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (active : 0 < i.remaining) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ stepLimit ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v := by
  obtain ⟨_,_,e,n,p,q,x,y⟩ := enter_pair g j active left right
  obtain ⟨_,_,f,k,r,w,z,d⟩ := run_pair g j x y
  obtain ⟨u,v,h,m,b1,b2,c1,c2⟩ := resume_pair g j z d
  refine ⟨u,v,e ++ f ++ h,?_,.append (.append p r) b1,.append (.append q w) b2,c1,c2⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n (Nat.le_trans k (call_limit i))) m

#print axioms enter_pair
#print axioms run_pair
#print axioms resume_pair
#print axioms call_limit
#print axioms step_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
