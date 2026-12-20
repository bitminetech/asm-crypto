import Proofs.KzgVerifyKzgProof.ARMState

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

open Wrapper (argPC callPC returnPC arguments)


def parameters (l : Layout) (c : Phase) (s : State) : Prop := match c with
  | .commitment => s.readReg64 .x0 = l.commitment ∧ s.readReg64 .x1 = l.worker.area
  | .z => s.readReg64 .x0 = l.z ∧ s.readReg64 .x1 = l.worker.z
  | .y => s.readReg64 .x0 = l.y ∧ s.readReg64 .x1 = l.worker.y
  | .proof => s.readReg64 .x0 = l.proof ∧ s.readReg64 .x1 = l.worker.proof
  | .verify => s.readReg64 .x0 = l.worker.setup ∧ s.readReg64 .x1 = l.worker.area ∧ s.readReg64 .x2 = l.valid

theorem Before.at_call (h : Before l v base fast a s c) :
    (arguments c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (h : Before l v base fast a s c) :
    parameters l c (arguments c s) := by

  obtain ⟨_,⟨_,settings,cm,z,y,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  · exact ⟨cm,congrArg (· + 8#64) work⟩
  · exact ⟨z,congrArg (· + 288#64) work⟩
  · exact ⟨y,congrArg (· + 320#64) work⟩
  · exact ⟨proof,congrArg (· + 144#64) work⟩
  · exact ⟨congrArg (· + 1179936#64) settings,work,valid⟩

theorem Before.registers (h : Before l v base fast a s c) :
    Registers l (stack a) (arguments c s) false := by
  obtain ⟨_,⟨sp,settings,cm,z,y,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals refine ⟨sp,settings,cm,z,y,proof,valid,?_,live⟩
  · exact congrArg (· + 8#64) work
  all_goals exact work

#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
