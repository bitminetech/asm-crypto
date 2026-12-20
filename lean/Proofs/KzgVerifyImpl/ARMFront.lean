import Proofs.KzgVerifyImpl.ARMChain
import Proofs.KzgVerifyImpl.ARMPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}


theorem Setup.front (p : Setup l arg base a) (q : Setup l arg base b) (same : Same a b) :
    ∃ e, List.length e = 11 ∧ Journey base a e (start a) ∧ Journey base b e (start b) := by
  have left := p.entry
  have right := q.entry
  have x : Effect l (stack a) (memory a) (memory a) := (Trail.refl _ _ _).toEffect
  have y : Effect l (stack b) (memory b) (memory b) := (Trail.refl _ _ _).toEffect
  have h := capture_linked a left.regs.pc left.regs.live (left.image _ x) left.aligned left.frame left.save
  have k := capture_linked b right.regs.pc right.regs.live (right.image _ y) right.aligned right.frame right.save
  rw [same.sp] at h
  exact ⟨_,rfl,.wrapper h,.wrapper k⟩

theorem Setup.through (p : Setup l arg base a) (q : Setup l arg base b) (same : Same a b) :
    ∃ e u v, List.length e ≤ 11 + bodyBound ∧
      Journey base a e u ∧ Journey base b e v ∧ AtExit l arg base a u ∧ AtExit l arg base b v := by
  obtain ⟨e,n,i,j⟩ := p.front q same
  obtain ⟨f,u,v,len,x,y,h,k⟩ := p.body q same p.entry.beginning q.entry.beginning
  exact ⟨e ++ f,u,v,by rw [List.length_append,n];exact Nat.add_le_add_left len _,
    .append i x,.append j y,h,k⟩

#print axioms Setup.front
#print axioms Setup.through

end Crypto.Kzg.VerifyImpl.ARM64.Stages
