import Proofs.KzgTrustedSetupOfBytes.ARMArrange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (arguments)

theorem Loop.index_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Loop l base fast a s c i.val) (j : Loop l base fast b t c i.val) :
    ∃ (e : List InstructionObservation) (u w : State), e.length ≤ 88 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e w ∧
      Indexed l base fast a u c i ∧ Indexed l base fast b w c i := by
  have ps := h.pc_at (i := i)
  have pt := j.pc_at (i := i)
  cases c
  case monomial =>
    exact ⟨[],s,t,by decide,.nil _ h.progress.regs.live,.nil _ j.progress.regs.live,
      ⟨ps,h.progress,h.cursor,fun h => by cases h⟩,⟨pt,j.progress,j.cursor,fun h => by cases h⟩⟩
  case second =>
    exact ⟨[],s,t,by decide,.nil _ h.progress.regs.live,.nil _ j.progress.regs.live,
      ⟨ps,h.progress,h.cursor,fun h => by cases h⟩,⟨pt,j.progress,j.cursor,fun h => by cases h⟩⟩
  case lagrange =>

    have left := Wrapper.reverse_linked (base := base) s ps h.progress.regs.live (p.image _ h.progress.effect)
    have right := Wrapper.reverse_linked (base := base) t pt j.progress.regs.live (q.image _ j.progress.effect)
    have stk : s.sp = t.sp := by
      rw [h.progress.regs.sp,j.progress.regs.sp]
      simp only [stack,Stack.body,sp]
    have eq : Wrapper.reverseLog s = Wrapper.reverseLog t := by
      rw [Wrapper.reverseLog,Wrapper.reverseLog,ps,pt,stk]
    rw [← eq] at right
    have x := reverse_preserves s
    have y := reverse_preserves t
    refine ⟨_,_,_,by simp [Wrapper.reverseLog,Crypto.BlsExpandMessageXmd.ARM64.observations],left,right,
      ⟨?_,h.progress.keep x.toSteady,h.cursor.keep x,fun _ => Wrapper.reverse_value (i := i) h.cursor.count⟩,
      ⟨?_,j.progress.keep y.toSteady,j.cursor.keep y,fun _ => Wrapper.reverse_value (i := i) j.cursor.count⟩⟩
    · change s.pc+8 = _
      rw [ps,BitVec.add_assoc]
      rfl
    · change t.pc+8 = _
      rw [pt,BitVec.add_assoc]
      rfl

theorem Loop.arguments_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Loop l base fast a s c i.val) (j : Loop l base fast b t c i.val) :
    ∃ (e : List InstructionObservation) (u w : State), e.length ≤ 94 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e w ∧
      AtCall l base fast a u c i ∧ AtCall l base fast b w c i := by
  obtain ⟨e,u,w,n,x,y,f,g⟩ := index_pair (i := i) p q sp h j
  obtain ⟨d,m,l1,l2⟩ := Indexed.pair p q sp f g
  refine ⟨_,_,_,?_,x.append l1,y.append l2,f.arrive,g.arrive⟩
  rw [List.length_append]
  omega

#print axioms Loop.index_pair
#print axioms Loop.arguments_pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
