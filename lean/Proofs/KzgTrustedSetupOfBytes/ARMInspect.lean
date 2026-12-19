import Proofs.KzgTrustedSetupOfBytes.ARMBegin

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

attribute [local irreducible] start prepared testedA testedB testedC

theorem first_sp (a : State) : (prepared a).sp = (start a).sp := by
  unfold prepared
  rfl

theorem Entry.first_base (p : Entry l base a) : (prepared a).readReg64 .x19 = l.lagrange.area.base := by
  exact p.lagrange

theorem Entry.first_run (p : Entry l base a) (pos : (prepared a).pc = base + 44#64) :
    LinkedExecution (imageAt base) (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.effect _
  unfold testedA
  refine Wrapper.first_linked _ pos ?_ (p.image _ frame) ?_
  · unfold prepared
    exact p.capture.live.trans p.regs.live
  · rw [p.first_base]
    exact frame.access.reads _ _ p.lagrangeRead

theorem Entry.first_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (pa : (prepared a).pc = base + 44#64) (pb : (prepared b).pc = base + 44#64) :
    ∃ e : List InstructionObservation, e.length = 4 ∧
      LinkedExecution (imageAt base) (prepared a) e (testedA a) ∧ LinkedExecution (imageAt base) (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    have pos : (firstTest (prepared a)).pc = (firstTest (prepared b)).pc := by
      have h := (p.first_pc pa).trans (q.first_pc pb).symm
      unfold testedA at h
      exact h
    rw [firstLog,firstLog,pos,pa,pb,first_sp,first_sp,p.capture.stack,q.capture.stack,sp,
      p.first_base,q.first_base]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

theorem middle_sp (a : State) : (testedA a).sp = (start a).sp := by
  unfold testedA prepared
  rfl

theorem Entry.middle_base (p : Entry l base a) : (testedA a).readReg64 .x20 = l.monomial.area.base := by
  unfold testedA
  exact p.monomial

theorem Entry.middle_run (p : Entry l base a) (pos : (testedA a).pc = base + 60#64) :
    LinkedExecution (imageAt base) (testedA a) (middleLog (testedA a)) (testedB a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedA a)) := by
    unfold testedA prepared
    exact p.effect.effect _
  unfold testedB
  refine Wrapper.middle_linked _ pos ?_ (p.image _ frame) ?_
  · unfold testedA prepared
    exact p.capture.live.trans p.regs.live
  · rw [p.middle_base]
    exact frame.access.reads _ _ p.monomialRead

theorem Entry.middle_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (pa : (testedA a).pc = base + 60#64) (pb : (testedA b).pc = base + 60#64) :
    ∃ e : List InstructionObservation, e.length = 3 ∧
      LinkedExecution (imageAt base) (testedA a) e (testedB a) ∧ LinkedExecution (imageAt base) (testedA b) e (testedB b) := by
  have eq : middleLog (testedA a) = middleLog (testedA b) := by
    have pos : (middleTest (testedA a)).pc = (middleTest (testedA b)).pc := by
      have h := (p.middle_pc pa).trans (q.middle_pc pb).symm
      unfold testedB at h
      exact h
    rw [middleLog,middleLog,pos,pa,pb,middle_sp,middle_sp,p.capture.stack,q.capture.stack,sp,
      p.middle_base,q.middle_base]
  exact ⟨_,rfl,p.middle_run pa,by rw [eq]; exact q.middle_run pb⟩

theorem last_sp (a : State) : (testedB a).sp = (start a).sp := by
  unfold testedB testedA prepared
  rfl

theorem Entry.last_base (p : Entry l base a) : (testedB a).readReg64 .x21 = l.second.area.base := by
  unfold testedB testedA
  exact p.second

theorem Entry.last_run (p : Entry l base a) (pos : (testedB a).pc = base + 72#64) :
    LinkedExecution (imageAt base) (testedB a) (lastLog (testedB a)) (testedC a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedB a)) := by
    unfold testedB testedA prepared
    exact p.effect.effect _
  unfold testedC
  refine Wrapper.last_linked _ pos ?_ (p.image _ frame) ?_
  · unfold testedB testedA prepared
    exact p.capture.live.trans p.regs.live
  · rw [p.last_base]
    exact frame.access.reads _ _ p.secondRead

theorem Entry.last_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (pa : (testedB a).pc = base + 72#64) (pb : (testedB b).pc = base + 72#64) :
    ∃ e : List InstructionObservation, e.length = 4 ∧
      LinkedExecution (imageAt base) (testedB a) e (testedC a) ∧ LinkedExecution (imageAt base) (testedB b) e (testedC b) := by
  have eq : lastLog (testedB a) = lastLog (testedB b) := by
    have pos : (lastTest (testedB a)).pc = (lastTest (testedB b)).pc := by
      have h := (p.last_pc pa).trans (q.last_pc pb).symm
      unfold testedC at h
      exact h
    rw [lastLog,lastLog,pos,pa,pb,last_sp,last_sp,p.capture.stack,q.capture.stack,sp,
      p.last_base,q.last_base]
  exact ⟨_,rfl,p.last_run pa,by rw [eq]; exact q.last_run pb⟩

#print axioms first_sp
#print axioms Entry.first_base
#print axioms Entry.first_run
#print axioms Entry.first_pair
#print axioms middle_sp
#print axioms Entry.middle_base
#print axioms Entry.middle_run
#print axioms Entry.middle_pair
#print axioms last_sp
#print axioms Entry.last_base
#print axioms Entry.last_run
#print axioms Entry.last_pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
