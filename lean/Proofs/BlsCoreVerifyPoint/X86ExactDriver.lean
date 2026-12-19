import Proofs.BlsHashToG2Point.X86Serial
import Proofs.BlsCoreVerifyPoint.ExactOutput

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

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining} {b : Cpu}

def ExactState (l : Layout) (s : Cpu) : Prop :=
  s.regs.get .rax = 0#64 → ExactOutput l (byteView s.mem)

theorem run_exact (g : Supply l base top auth a) (j : Supply l base top auth b)
    (x : AtEntry l base top a i active s) (y : AtEntry l base top b i active t) :
    ∃ u v e, List.length e ≤ callBound i ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      AtReturn l base top a i active u ∧ AtReturn l base top b i active v ∧
      ((i.advance l) = .success → ExactOutput l (byteView u.mem)) ∧ ((i.advance l) = .success → ExactOutput l (byteView v.mem)) := by
  obtain ⟨u,v,ev,n,p,q⟩ := Request.pair (g.request x) (j.request y)
    (x.stack.trans y.stack.symm) (x.link.trans y.link.symm)
  exact ⟨u,v,ev,n,.child x p.path,.child y q.path,x.finish g.room p,y.finish j.room q,
    ExactOutput.step active x.data p.effect,ExactOutput.step active y.data q.effect⟩

theorem resume_exact (g : Supply l base top auth a) (j : Supply l base top auth b)
    (left : AtReturn l base top a i active s) (right : AtReturn l base top b i active t)
    (ex : ((i.advance l) = .success → ExactOutput l (byteView s.mem))) (ey : ((i.advance l) = .success → ExactOutput l (byteView t.mem))) :
    ∃ u v e, List.length e ≤ 2 ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v ∧
      ((i.advance l) = .success → ExactOutput l (byteView u.mem)) ∧ ((i.advance l) = .success → ExactOutput l (byteView v.mem)) := by
  have x := g.ready left.frame left.live
  have y := j.ready right.frame right.live
  obtain ⟨u,v,ev,n,p,q⟩ := continue_pair active x y left.pc right.pc left.test right.test
  exact ⟨u,v,ev,n,.wrapper x p.replay,.wrapper y q.replay,left.next p,right.next q,
    by rw [p.memory]; exact ex,by rw [q.memory]; exact ey⟩

theorem step_exact (g : Supply l base top auth a) (j : Supply l base top auth b)
    (active : 0 < i.remaining) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ stepLimit ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v ∧
      ((i.advance l) = .success → ExactOutput l (byteView u.mem)) ∧ ((i.advance l) = .success → ExactOutput l (byteView v.mem)) := by
  obtain ⟨_,_,e,n,p,q,x,y⟩ := enter_pair g j active left right
  obtain ⟨_,_,f,k,r,w,z,d,ex,ey⟩ := run_exact g j x y
  obtain ⟨u,v,h,m,b1,b2,c1,c2,hx,hy⟩ := resume_exact g j z d ex ey
  refine ⟨u,v,e ++ f ++ h,?_,.append (.append p r) b1,.append (.append q w) b2,c1,c2,hx,hy⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n (Nat.le_trans k (call_limit i))) m

theorem exit_exact (g : Supply l base top auth a) (j : Supply l base top auth b)
    (last : i.remaining = 0) (left : Cursor l base top a i s) (right : Cursor l base top b i t)
    (ex : (i = .success → ExactOutput l (byteView s.mem))) (ey : (i = .success → ExactOutput l (byteView t.mem))) :
    ∃ u v e, List.length e ≤ 1 ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v ∧
      ExactState l u ∧ ExactState l v := by
  have exits : i = .success ∨ i = .failure := by
    cases i <;> simp [Phase.remaining] at last ⊢
  rcases exits with rfl | rfl
  · exact ⟨_,_,_,Nat.le_refl _,reset_replay g left,reset_replay j right,left.accepted,right.accepted,
      fun _ => ex rfl,fun _ => ey rfl⟩
  · exact ⟨s,t,[],Nat.zero_le _,.wrapper (g.ready left.frame left.live) (.nil _),
      .wrapper (j.ready right.frame right.live) (.nil _),left.rejected,right.rejected,
      fun h => by have := (left.failure rfl).symm.trans h; contradiction,
      fun h => by have := (right.failure rfl).symm.trans h; contradiction⟩

def exactDriver (l : Layout) (base top : BitVec 64) (auth : Authority) : PhaseRunner (Cpu × Cpu) Event where
  run x log y := x.1 = y.1 ∧ Path l base top auth x.2 log y.2
  append p q := ⟨p.1.trans q.1,.append p.2 q.2⟩
  cursor i x := Supply l base top auth x.1 ∧ Cursor l base top x.1 i x.2 ∧
    (i = .success → ExactOutput l (byteView x.2.mem))
  finished x := Epilogue l base top x.1 x.2 ∧ ExactState l x.2
  stepBound := stepLimit
  exitBound := 1

theorem exactDriving : (exactDriver l base top auth).Step l := by
  intro i left right active x y
  obtain ⟨u,v,e,n,p,q,c,d,hx,hy⟩ := step_exact x.1 y.1 active x.2.1 y.2.1
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨x.1,c,hx⟩,⟨y.1,d,hy⟩⟩

theorem exactLeaving : (exactDriver l base top auth).Finish := by
  intro i left right last x y
  obtain ⟨u,v,e,n,p,q,c,d,hx,hy⟩ := exit_exact x.1 y.1 last x.2.1 y.2.1 x.2.2 y.2.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨c,hx⟩,⟨d,hy⟩⟩

theorem suffix_exact (g : Supply l base top auth a) (j : Supply l base top auth b)
    (left : Cursor l base top a .field0 s) (right : Cursor l base top b .field0 t) :
    ∃ u v e, List.length e ≤ suffixBound ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨u,v,e,n,⟨ha,p⟩,⟨hb,q⟩,c,d⟩ := (exactDriver l base top auth).suffix
    (s := (a,s)) (t := (b,t)) (exactDriving) exactLeaving ⟨g,left,by intro h; contradiction⟩
      ⟨j,right,by intro h; contradiction⟩
  change a = u.1 at ha
  change b = v.1 at hb
  exact ⟨u.2,v.2,e,n,p,q,by rw [ha]; exact c.1,by rw [hb]; exact d.1,c.2,d.2⟩

#print axioms run_exact
#print axioms resume_exact
#print axioms step_exact
#print axioms exit_exact
#print axioms exactDriving
#print axioms exactLeaving
#print axioms suffix_exact

end Crypto.BlsHashToG2Point.X86_64.Stages
