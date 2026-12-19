import Proofs.KzgTrustedSetupOfBytes.ARMAfter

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
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

theorem Back.linked (p : Entry l base a) (h : Back l base fast a s c i) :
    LinkedExecution (imageAt base) s (testLog c s) (tested c s) :=
  test_linked c s h.pc h.regs.live (p.image _ h.effect)

theorem Back.pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Back l base fast a s c i) (j : Back l base fast b t c i) (same : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ e : List InstructionObservation, e.length = 1 ∧
      LinkedExecution (imageAt base) s e (tested c s) ∧ LinkedExecution (imageAt base) t e (tested c t) := by
  have eq : testLog c s = testLog c t := by
    have stk : s.sp = t.sp := by
      rw [h.regs.sp,j.regs.sp]
      simp only [stack,Stack.body,sp]

    have pos : (tested c s).pc = (tested c t).pc := by rw [h.test_pc,j.test_pc,same]
    rw [testLog,testLog,pos,h.pc,j.pc,stk]
  exact ⟨_,rfl,h.linked p,by rw [eq];exact j.linked q⟩

theorem Next.linked (p : Entry l base a) (h : Next l base fast a s c i) :
    LinkedExecution (imageAt base) s (bumpLog c s) (bumped c s) :=
  bump_linked c s h.pc h.progress.regs.live (p.image _ h.progress.effect)

theorem Next.pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Next l base fast a s c i) (j : Next l base fast b t c i) :
    ∃ e : List InstructionObservation, e.length = 3 ∧
      LinkedExecution (imageAt base) s e (bumped c s) ∧ LinkedExecution (imageAt base) t e (bumped c t) := by
  have eq : bumpLog c s = bumpLog c t := by
    have stk : s.sp = t.sp := by
      rw [h.progress.regs.sp,j.progress.regs.sp]
      simp only [stack,Stack.body,sp]

    have pos : (bumped c s).pc = (bumped c t).pc := h.advance.pc.trans j.advance.pc.symm
    rw [bumpLog,bumpLog,pos,h.pc,j.pc,stk]
  exact ⟨_,rfl,h.linked p,by rw [eq];exact j.linked q⟩

theorem Back.resume (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Back l base fast a s c i) (j : Back l base fast b t c i)
    (same : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ (e : List InstructionObservation) (u w : State), e.length ≤ 5 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e w ∧
      ((Ready l base fast .invalid a u ∧ Ready l base fast .invalid b w) ∨
        (Loop l base fast a u c (i.val+1) ∧ Loop l base fast b w c (i.val+1))) := by
  obtain ⟨e,n,left,right⟩ := Back.pair p q sp h j same
  by_cases good : s.readReg64 .x0 = 0
  · have x := h.passed good
    have y := j.passed (same.symm.trans good)
    obtain ⟨d,m,l1,l2⟩ := Next.pair p q sp x y
    refine ⟨_,_,_,?_,left.append l1,right.append l2,.inr ⟨x.advance,y.advance⟩⟩
    rw [List.length_append]
    omega
  · exact ⟨_,_,_,by omega,left,right,.inl ⟨h.failed good,j.failed (fun z => good (same.trans z))⟩⟩

#print axioms Back.linked
#print axioms Back.pair
#print axioms Next.linked
#print axioms Next.pair
#print axioms Back.resume

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
