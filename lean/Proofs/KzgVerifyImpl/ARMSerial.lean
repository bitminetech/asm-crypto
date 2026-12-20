import Proofs.KzgVerifyImpl.ARMFixed
import Proofs.KzgVerifyImpl.ARMClose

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


noncomputable def instructionBound : Nat := 11 + bodyBound + 7

theorem Setup.serial (fast : Bool) (p : Setup l arg base a) (q : Setup l arg base b) (same : Same a b) :
    ∃ e u v, List.length e ≤ instructionBound ∧
      Journey base a e u ∧ Journey base b e v ∧
      Outcome l arg fast a u ∧ Outcome l arg fast b v := by
  obtain ⟨e,s,t,bound,left,right,h,k⟩ := p.through q same
  obtain ⟨f,len,x,y,i,j⟩ := close_pair (fast := fast) p.entry q.entry h k left.fixed right.fixed same.link same.sp
  refine ⟨e ++ f,_,_,?_,.append left (.wrapper x),
    .append right (.wrapper y),i,j⟩
  simp only [List.length_append,len]
  exact Nat.add_le_add_right bound _

#print axioms Setup.serial

end Crypto.Kzg.VerifyImpl.ARM64.Stages
