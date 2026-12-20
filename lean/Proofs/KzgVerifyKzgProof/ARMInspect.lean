import Proofs.KzgVerifyKzgProof.ARMBegin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

attribute [local irreducible] start prepared testedA

theorem first_sp (a : State) : (prepared a).sp = (start a).sp := by
  unfold prepared
  rfl

theorem Entry.first_run (p : Entry l v base a) (pos : (prepared a).pc = base + 56#64) :
    LinkedExecution (imageAt base) (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l v (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.toEffect
  unfold testedA
  refine Wrapper.first_linked _ pos ?_ (p.image _ frame) ?_
  · unfold prepared
    exact p.capture.live.trans p.regs.live
  · rw [p.scratch]
    exact frame.access.reads _ _ p.headerRead

theorem Entry.first_pair (p : Entry l v base a) (q : Entry l v base b) (sp : a.sp = b.sp)
    (pa : (prepared a).pc = base + 56#64) (pb : (prepared b).pc = base + 56#64) :
    ∃ e : List InstructionObservation, e.length = 5 ∧
      LinkedExecution (imageAt base) (prepared a) e (testedA a) ∧ LinkedExecution (imageAt base) (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    have pos : (firstTest (prepared a)).pc = (firstTest (prepared b)).pc := by
      have h := p.first_pc.trans q.first_pc.symm
      unfold testedA at h
      exact h
    rw [firstLog,firstLog,pos,pa,pb,first_sp,first_sp,p.capture.stack,q.capture.stack,sp,
      p.scratch,q.scratch]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

#print axioms first_sp
#print axioms Entry.first_run
#print axioms Entry.first_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
