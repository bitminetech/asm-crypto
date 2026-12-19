import Proofs.BlsHashToG2Point.RISCVSerial
import Proofs.BlsCoreVerifyPoint.ExactOutput

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {a s t u v : CPU} {i : Phase} {e f : List (List Access)} {active : 0 < i.remaining} {b : CPU}

def ExactState (l : Layout) (s : CPU) : Prop :=
  s.reg 10#5 = 0#64 → ExactOutput l s.mem

theorem run_exact (g : Supply l base top sc a) (j : Supply l base top sc b) (ram : CofactorSpace l base top sc)
    (x : AtEntry l base top a i active s) (y : AtEntry l base top b i active t) :
    ∃ u v e, List.length e ≤ callBound i ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      AtReturn l base top a i active u ∧ AtReturn l base top b i active v ∧
      ((i.advance l) = .success → ExactOutput l u.mem) ∧ ((i.advance l) = .success → ExactOutput l v.mem) := by
  obtain ⟨u,v,ev,n,p,q⟩ := Request.pair (g.request x) (j.request y)
    (x.stack.trans y.stack.symm) (x.link.trans y.link.symm) (ram.board x) (ram.board y)
  exact ⟨u,v,ev,n,.child x p.path,.child y q.path,x.finish g.room p,y.finish j.room q,
    ExactOutput.step active x.data p.effect,ExactOutput.step active y.data q.effect⟩

theorem resume_exact (g : Supply l base top sc a) (j : Supply l base top sc b)
    (left : AtReturn l base top a i active s) (right : AtReturn l base top b i active t)
    (ex : ((i.advance l) = .success → ExactOutput l s.mem)) (ey : ((i.advance l) = .success → ExactOutput l t.mem)) :
    ∃ u v e, List.length e ≤ 2 ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v ∧
      ((i.advance l) = .success → ExactOutput l u.mem) ∧ ((i.advance l) = .success → ExactOutput l v.mem) := by
  have x := g.ready left.frame
  have y := j.ready right.frame
  obtain ⟨u,v,ev,n,p,q⟩ := continue_pair active x y left.pc right.pc left.test right.test
  exact ⟨u,v,ev,n,.wrapper x p.replay,.wrapper y q.replay,left.next p,right.next q,
    by rw [p.memory]; exact ex,by rw [q.memory]; exact ey⟩

theorem step_exact (g : Supply l base top sc a) (j : Supply l base top sc b) (ram : CofactorSpace l base top sc)
    (active : 0 < i.remaining) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ stepLimit ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Cursor l base top a (i.advance l) u ∧ Cursor l base top b (i.advance l) v ∧
      ((i.advance l) = .success → ExactOutput l u.mem) ∧ ((i.advance l) = .success → ExactOutput l v.mem) := by
  obtain ⟨_,_,e,n,p,q,x,y⟩ := enter_pair g j active left right
  obtain ⟨_,_,f,k,r,w,z,d,ex,ey⟩ := run_exact g j ram x y
  obtain ⟨u,v,h,m,b1,b2,c1,c2,hx,hy⟩ := resume_exact g j z d ex ey
  refine ⟨u,v,e ++ f ++ h,?_,.append (.append p r) b1,.append (.append q w) b2,c1,c2,hx,hy⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n (Nat.le_trans k (call_limit i))) m

theorem exit_exact (g : Supply l base top sc a) (j : Supply l base top sc b)
    (last : i.remaining = 0) (left : Cursor l base top a i s) (right : Cursor l base top b i t)
    (ex : (i = .success → ExactOutput l s.mem)) (ey : (i = .success → ExactOutput l t.mem)) :
    ∃ u v e, List.length e ≤ 1 ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v ∧
      ExactState l u ∧ ExactState l v := by
  have exits : i = .success ∨ i = .failure := by
    cases i <;> simp [Phase.remaining] at last ⊢
  rcases exits with rfl | rfl
  · exact ⟨_,_,_,Nat.le_refl _,reset_replay g left,reset_replay j right,left.accepted,right.accepted,
      fun _ => ex rfl,fun _ => ey rfl⟩
  · exact ⟨s,t,[],Nat.zero_le _,.wrapper (g.ready left.frame) (.nil _),
      .wrapper (j.ready right.frame) (.nil _),left.rejected,right.rejected,
      fun h => by have := (left.failure rfl).symm.trans h; contradiction,
      fun h => by have := (right.failure rfl).symm.trans h; contradiction⟩

def exactDriver (l : Layout) (base top : BitVec 64) (sc : BorrowScope) : PhaseRunner (CPU × CPU) (List Access) where
  run x log y := x.1 = y.1 ∧ Path l base top sc x.2 log y.2
  append p q := ⟨p.1.trans q.1,.append p.2 q.2⟩
  cursor i x := Supply l base top sc x.1 ∧ Cursor l base top x.1 i x.2 ∧
    (i = .success → ExactOutput l x.2.mem)
  finished x := Epilogue l base top x.1 x.2 ∧ ExactState l x.2
  stepBound := stepLimit
  exitBound := 1

theorem exactDriving (ram : CofactorSpace l base top sc) : (exactDriver l base top sc).Step l := by
  intro i left right active x y
  obtain ⟨u,v,e,n,p,q,c,d,hx,hy⟩ := step_exact x.1 y.1 ram active x.2.1 y.2.1
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨x.1,c,hx⟩,⟨y.1,d,hy⟩⟩

theorem exactLeaving : (exactDriver l base top sc).Finish := by
  intro i left right last x y
  obtain ⟨u,v,e,n,p,q,c,d,hx,hy⟩ := exit_exact x.1 y.1 last x.2.1 y.2.1 x.2.2 y.2.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨c,hx⟩,⟨d,hy⟩⟩

theorem suffix_exact (g : Supply l base top sc a) (j : Supply l base top sc b) (ram : CofactorSpace l base top sc)
    (left : Cursor l base top a .field0 s) (right : Cursor l base top b .field0 t) :
    ∃ u v e, List.length e ≤ suffixBound ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨u,v,e,n,⟨ha,p⟩,⟨hb,q⟩,c,d⟩ := (exactDriver l base top sc).suffix
    (s := (a,s)) (t := (b,t)) (exactDriving ram) exactLeaving ⟨g,left,by intro h; contradiction⟩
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

end Crypto.BlsHashToG2Point.RISCV64.Stages
