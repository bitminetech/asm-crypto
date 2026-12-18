import Proofs.BlsHashToG2Point.ARMReset

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

structure Epilogue (l : Layout) (base top : BitVec 64) (a s : Arm64.State) : Prop where
  pc : s.pc = base + 220#64
  stack : s.sp = top
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0
  frame : Footprint l top 2912 a.mem s.mem (if s.readReg64 .x0 = 0#64 then .success else .failure)
  answer : Answer l s.mem (s.readReg64 .x0)

variable {l : Layout} {base top : BitVec 64} {a s t u v : Arm64.State} {i : Phase} {e f : List InstructionObservation} {active : 0 < i.remaining} {b : Arm64.State}


theorem Cursor.rejected (h : Cursor l base top a .failure s) :
    Epilogue l base top a s := by
  refine ⟨h.pc,h.stack,h.live,h.platform,h.vectors,h.fpsr,h.threadPointer,?_,?_⟩ <;> rw [h.failure rfl]
  · exact h.frame
  · exact h.data


theorem Cursor.accepted (h : Cursor l base top a .success s) :
    Epilogue l base top a (reset s) := by
  have start : s.pc = base + 216#64 := h.pc
  have zero : (reset s).readReg64 .x0 = 0#64 := by
    rfl
  refine ⟨?_,?_, ?_ ,?_ ,?_ ,?_ ,?_ ,?_,?_⟩
  · change s.pc + 4#64 = _
    rw [start,BitVec.add_assoc]
    rfl
  · exact h.stack
  · exact h.live
  · exact h.platform
  · exact h.vectors
  · exact h.fpsr
  · exact h.threadPointer
  · rw [zero]; exact h.frame
  · rw [zero]; exact h.data

theorem exit_pair (g : Supply l base top a) (j : Supply l base top b)
    (last : i.remaining = 0) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ 1 ∧ Path l base top s e u ∧ Path l base top t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  have exits : i = .success ∨ i = .failure := by
    cases i <;> simp [Phase.remaining] at last ⊢
  rcases exits with rfl | rfl
  · exact ⟨_,_,_,Nat.le_refl _,reset_replay g left,reset_replay j right,left.accepted,right.accepted⟩
  · exact ⟨s,t,[],Nat.zero_le _,.wrapper (g.ready left.frame left.live) (.nil _ left.live),
      .wrapper (j.ready right.frame right.live) (.nil _ right.live),left.rejected,right.rejected⟩

def driver (l : Layout) (base top : BitVec 64) : PhaseRunner (Arm64.State × Arm64.State) InstructionObservation where
  run x log y := x.1 = y.1 ∧ Path l base top x.2 log y.2
  append p q := ⟨p.1.trans q.1,.append p.2 q.2⟩
  cursor i x := Supply l base top x.1 ∧ Cursor l base top x.1 i x.2
  finished x := Epilogue l base top x.1 x.2
  stepBound := stepLimit
  exitBound := 1

theorem driving : (driver l base top).Step l := by
  intro i left right active x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := step_pair x.1 y.1 active x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨x.1,c⟩,⟨y.1,d⟩⟩

theorem leaving : (driver l base top).Finish := by
  intro i left right last x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := exit_pair x.1 y.1 last x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,c,d⟩

def suffixBound := 10 * stepLimit + 1

theorem suffix_pair (g : Supply l base top a) (j : Supply l base top b)
    (left : Cursor l base top a .field0 s) (right : Cursor l base top b .field0 t) :
    ∃ u v e, List.length e ≤ suffixBound ∧ Path l base top s e u ∧ Path l base top t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  obtain ⟨u,v,e,n,⟨ha,p⟩,⟨hb,q⟩,c,d⟩ := (driver l base top).suffix
    (s := (a,s)) (t := (b,t)) (driving) leaving ⟨g,left⟩ ⟨j,right⟩
  change a = u.1 at ha
  change b = v.1 at hb
  exact ⟨u.2,v.2,e,n,p,q,by rw [ha]; exact c,by rw [hb]; exact d⟩

#print axioms Cursor.rejected
#print axioms Cursor.accepted
#print axioms exit_pair
#print axioms driving
#print axioms leaving
#print axioms suffix_pair

end Crypto.BlsHashToG2Point.ARM64.Stages
