import Proofs.BlsHashToG2Point.X86Reset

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

structure Epilogue (l : Layout) (base top : BitVec 64) (a s : Cpu) : Prop where
  pc : s.rip = base + 278#64
  stack : s.regs.get .rsp = top
  live : s.ms = none
  platform : platformState s = platformState a
  frame : Footprint l top 2752 (byteView a.mem) (byteView s.mem) (if s.regs.get .rax = 0#64 then .success else .failure)
  answer : Answer l (byteView s.mem) (s.regs.get .rax)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining} {b : Cpu}

omit [FeatureProfile] in
theorem Cursor.rejected (h : Cursor l base top a .failure s) :
    Epilogue l base top a s := by
  refine ⟨h.pc,h.stack,h.live,h.platform,?_,?_⟩ <;> rw [h.failure rfl]
  · exact h.frame
  · exact h.data

omit [FeatureProfile] in
theorem Cursor.accepted (h : Cursor l base top a .success s) :
    Epilogue l base top a (reset s) := by
  have start : s.rip = base + 273#64 := h.pc
  have zero : (reset s).regs.get .rax = 0#64 := by
    simp [reset,Regs.get_set_same]
  refine ⟨?_,?_, ?_ ,?_ ,?_,?_⟩
  · change s.rip + 5#64 = _
    rw [start,BitVec.add_assoc]
    rfl
  · simpa (config := {decide := true}) [reset,Regs.get_set_ne] using h.stack
  · exact h.live
  · exact h.platform
  · rw [zero]; exact h.frame
  · rw [zero]; exact h.data

theorem exit_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (last : i.remaining = 0) (left : Cursor l base top a i s) (right : Cursor l base top b i t) :
    ∃ u v e, List.length e ≤ 1 ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  have exits : i = .success ∨ i = .failure := by
    cases i <;> simp [Phase.remaining] at last ⊢
  rcases exits with rfl | rfl
  · exact ⟨_,_,_,Nat.le_refl _,reset_replay g left,reset_replay j right,left.accepted,right.accepted⟩
  · exact ⟨s,t,[],Nat.zero_le _,.wrapper (g.ready left.frame left.live) (.nil _),
      .wrapper (j.ready right.frame right.live) (.nil _),left.rejected,right.rejected⟩

def driver (l : Layout) (base top : BitVec 64) (auth : Authority) : PhaseRunner (Cpu × Cpu) Event where
  run x log y := x.1 = y.1 ∧ Path l base top auth x.2 log y.2
  append p q := ⟨p.1.trans q.1,.append p.2 q.2⟩
  cursor i x := Supply l base top auth x.1 ∧ Cursor l base top x.1 i x.2
  finished x := Epilogue l base top x.1 x.2
  stepBound := stepLimit
  exitBound := 1

theorem driving : (driver l base top auth).Step l := by
  intro i left right active x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := step_pair x.1 y.1 active x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,⟨x.1,c⟩,⟨y.1,d⟩⟩

theorem leaving : (driver l base top auth).Finish := by
  intro i left right last x y
  obtain ⟨u,v,e,n,p,q,c,d⟩ := exit_pair x.1 y.1 last x.2 y.2
  exact ⟨(left.1,u),(right.1,v),e,n,⟨rfl,p⟩,⟨rfl,q⟩,c,d⟩

def suffixBound := 10 * stepLimit + 1

theorem suffix_pair (g : Supply l base top auth a) (j : Supply l base top auth b)
    (left : Cursor l base top a .field0 s) (right : Cursor l base top b .field0 t) :
    ∃ u v e, List.length e ≤ suffixBound ∧ Path l base top auth s e u ∧ Path l base top auth t e v ∧
      Epilogue l base top a u ∧ Epilogue l base top b v := by
  obtain ⟨u,v,e,n,⟨ha,p⟩,⟨hb,q⟩,c,d⟩ := (driver l base top auth).suffix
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

end Crypto.BlsHashToG2Point.X86_64.Stages
