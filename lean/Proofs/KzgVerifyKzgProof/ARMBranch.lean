import Proofs.KzgVerifyKzgProof.ARMDecide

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

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (tested testLog failurePC)

theorem Resumed.branch (p : Entry l v base a) (h : Resumed l v base fast a s c) :
    LinkedExecution (imageAt base) s (testLog c s) (tested c s) :=
  Wrapper.test_linked c s h.localTest h.pc h.regs.live (p.image _ h.step.trail.toEffect)

theorem Resumed.branch_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Resumed l v base fast a s c) (g : Resumed l v base fast b t c) (sp : a.sp = b.sp) :
    ∃ e, List.length e = 1 ∧
      LinkedExecution (imageAt base) s e (tested c s) ∧
      LinkedExecution (imageAt base) t e (tested c t) := by
  have eq : (testLog c s) = (testLog c t) := by
    rw [testLog,testLog,h.pc,g.pc,h.dest,g.dest,h.regs.sp,g.regs.sp]
    simp only [stack,Stack.body,sp]
  exact ⟨_,rfl,h.branch p,by rw [eq];exact g.branch q⟩

#print axioms Resumed.branch
#print axioms Resumed.branch_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
