import Proofs.KzgVerifyBlobKzgProof.ARMParseBack
import Proofs.KzgVerifyBlobKzgProof.ARMCalculation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper (tested testLog failurePC)


structure ForChallenge (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.Follow.argPC .challenge)
  regs : Registers l (stack a) s false
  step : Progress l v fast a s
  commitment : Commitment l v (memory s)
  poly : PolynomialAt l v (memory s)

theorem AfterParse.dest (h : AfterParse l v base fast a s) :
    (tested .parse s).pc = base + BitVec.ofNat 64
      (if parseCode v = 0 then Wrapper.Follow.argPC .challenge else failurePC .parse) := by
  simp only [tested,h.pc,h.result.code,BitVec.add_assoc]
  split <;> rfl

theorem AfterParse.advance (h : AfterParse l v base fast a s) (ok : parseCode v = 0) :
    ForChallenge l v base fast a (tested .parse s) := by
  have dest := h.dest
  rw [if_pos ok] at dest
  exact ⟨dest,⟨h.regs.sp,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work,h.regs.live⟩,
    ⟨h.step.room,h.step.trail,h.step.saved,⟨h.step.fixed.platform,h.step.fixed.vectors,h.step.fixed.scalar,h.step.fixed.fpsr,h.step.fixed.threadPointer⟩⟩,h.commitment,h.result.encoded (h.result.code.trans ok)⟩

theorem AfterParse.reject (p : Entry l v base a) (h : AfterParse l v base fast a s) (bad : parseCode v ≠ 0) :
    Bypass l v base fast a (tested .parse s) := by
  have dest := h.dest
  rw [if_neg bad] at dest
  exact ⟨dest,h.regs.sp,h.step.saved,
    h.result.invalid h.step.trail ⟨p.inputs.valid,h.step.room⟩ h.commitment
      (fun zero => bad (h.result.code.symm.trans zero)),h.regs.live,⟨h.step.fixed.platform,h.step.fixed.vectors,h.step.fixed.scalar,h.step.fixed.fpsr,h.step.fixed.threadPointer⟩⟩

theorem AfterParse.branch (p : Entry l v base a) (h : AfterParse l v base fast a s) :
    LinkedExecution (imageAt base) s (testLog .parse s) (tested .parse s) :=
  Wrapper.test_linked .parse s (by decide) h.pc h.regs.live (p.image _ h.step.trail.toEffect)

theorem AfterParse.branch_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : AfterParse l v base fast a s) (g : AfterParse l v base fast b t) (sp : a.sp = b.sp) :
    ∃ e, List.length e = 1 ∧
      LinkedExecution (imageAt base) s e (tested .parse s) ∧
      LinkedExecution (imageAt base) t e (tested .parse t) := by
  have eq : (testLog .parse s) = (testLog .parse t) := by
    rw [testLog,testLog,h.pc,g.pc,h.dest,g.dest,h.regs.sp,g.regs.sp]
    simp only [stack,Stack.body,sp]
  exact ⟨_,rfl,h.branch p,by rw [eq];exact g.branch q⟩

#print axioms AfterParse.dest
#print axioms AfterParse.advance
#print axioms AfterParse.reject
#print axioms AfterParse.branch
#print axioms AfterParse.branch_pair

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
