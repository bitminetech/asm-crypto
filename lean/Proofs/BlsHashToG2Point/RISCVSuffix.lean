import Proofs.BlsHashToG2Point.RISCVReset

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

structure Epilogue (l : Layout) (base top : BitVec 64) (a s : CPU) : Prop where
  pc : s.pc = base + 210#64
  stack : s.reg 2 = top
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4
  frame : Footprint l top 2976 a.mem s.mem (if s.reg 10#5 = 0#64 then .success else .failure)
  answer : Answer l s.mem (s.reg 10#5)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {a s t u v : CPU} {i : Phase} {e f : List (List Access)} {active : 0 < i.remaining} {b : CPU}


theorem Cursor.rejected (h : Cursor l base top a .failure s) :
    Epilogue l base top a s := by
  refine ⟨h.pc,h.stack,h.gp,h.tp,?_,?_⟩ <;> rw [h.failure rfl]
  · exact h.frame
  · exact h.data


theorem Cursor.accepted (h : Cursor l base top a .success s) :
    Epilogue l base top a (reset s) := by
  have start : s.pc = base + 208#64 := h.pc
  have zero : (reset s).reg 10#5 = 0#64 := by
    simp (config := {decide := true}) [reset,Crypto.RISCV64.reg_put]
  refine ⟨?_,?_, ?_ ,?_ ,?_,?_⟩
  · change s.pc + 2#64 = _
    rw [start,BitVec.add_assoc]
    rfl
  · simpa (config := {decide := true}) [reset,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.stack
  · simpa (config := {decide := true}) [reset,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.gp
  · simpa (config := {decide := true}) [reset,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.tp
  · rw [zero]; exact h.frame
  · rw [zero]; exact h.data

theorem exit_pair (g : Supply l base top sc a) (j : Supply l base top sc b)
    (last : i.remaining = 0) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ 1 ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  have exits : i = .success ∨ i = .failure := by
    cases i <;> simp [Phase.remaining] at last ⊢
  rcases exits with rfl | rfl
  · exact ⟨_,_,_,Nat.le_refl _,reset_replay g left,reset_replay j right,left.accepted,right.accepted⟩
  · exact ⟨s,t,[],Nat.zero_le _,.wrapper (g.ready left.frame) (.nil _),
      .wrapper (j.ready right.frame) (.nil _),left.rejected,right.rejected⟩

def driver (l : Layout) (base top : BitVec 64) (sc : BorrowScope) : PhaseRunner (CPU × CPU) (List Access) where
  run x log y := x.1 = y.1 ∧ Path l base top sc x.2 log y.2
  append p q := ⟨p.1.trans q.1,.append p.2 q.2⟩
  cursor i x := Supply l base top sc x.1 ∧ Cursor l base top x.1 i x.2
  finished x := Epilogue l base top x.1 x.2
  stepBound := stepLimit
  exitBound := 1

theorem driving (ram : CofactorSpace l base top sc) : (driver l base top sc).Step l := by
  intro i left right active x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := step_pair x.1 y.1 ram active x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨x.1,c⟩,⟨y.1,d⟩⟩

theorem leaving : (driver l base top sc).Finish := by
  intro i left right last x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := exit_pair x.1 y.1 last x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,c,d⟩

def suffixBound := 10 * stepLimit + 1

theorem suffix_pair (g : Supply l base top sc a) (j : Supply l base top sc b) (ram : CofactorSpace l base top sc)
    (left : Cursor l base top a .field0 s) (right : Cursor l base top b .field0 t) :
    ∃ u v e, List.length e ≤ suffixBound ∧ Path l base top sc s e u ∧ Path l base top sc t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  obtain ⟨u,v,e,n,⟨ha,p⟩,⟨hb,q⟩,c,d⟩ := (driver l base top sc).suffix
    (s := (a,s)) (t := (b,t)) (driving ram) leaving ⟨g,left⟩ ⟨j,right⟩
  change a = u.1 at ha
  change b = v.1 at hb
  exact ⟨u.2,v.2,e,n,p,q,by rw [ha]; exact c,by rw [hb]; exact d⟩

#print axioms Cursor.rejected
#print axioms Cursor.accepted
#print axioms exit_pair
#print axioms driving
#print axioms leaving
#print axioms suffix_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
