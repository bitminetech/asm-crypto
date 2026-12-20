import Proofs.KzgVerifyBlobKzgProof.ARMState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)


def parameters (l : Layout) (base : Address) (c : Phase) (s : State) : Prop := match c with
  | .commitment => s.readReg64 .x0 = l.commitment ∧ s.readReg64 .x1 = l.worker.area
  | .parse => s.readReg64 .x0 = l.blob ∧ s.readReg64 .x1 = base + 7456#64 ∧ s.readReg64 .x2 = l.poly.base
  | .proof => s.readReg64 .x0 = l.proof ∧ s.readReg64 .x1 = l.worker.proof
  | .verify => s.readReg64 .x0 = l.worker.setup ∧ s.readReg64 .x1 = l.worker.area ∧ s.readReg64 .x2 = l.valid

theorem Before.at_call (h : Before l v base fast a s c) :
    (arguments c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (h : Before l v base fast a s c) :
    parameters l base c (arguments c s) := by
  obtain ⟨pc,⟨sp,settings,blob,cm,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals simp only [parameters,arguments,pc,argPC,BitVec.add_assoc]
  · exact ⟨cm,congrArg (· + 131080#64) work⟩
  · exact ⟨blob,rfl,work.2⟩
  · exact ⟨proof,congrArg (· + 144#64) work.1⟩
  · exact ⟨congrArg (· + 1179936#64) settings,work.1,valid⟩

theorem Before.registers (h : Before l v base fast a s c) :
    Registers l (stack a) (arguments c s) false := by

  obtain ⟨_,⟨sp,settings,blob,cm,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals refine ⟨sp,settings,blob,cm,proof,valid,?_,live⟩
  · exact ⟨congrArg (· + 131080#64) work,congrArg (· + 8#64) work⟩
  all_goals exact work

#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
