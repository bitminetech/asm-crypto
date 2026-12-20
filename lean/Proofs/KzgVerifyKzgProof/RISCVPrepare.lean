import Proofs.KzgVerifyKzgProof.RISCVState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)


def parameters (l : Layout) (c : Phase) (s : CPU) : Prop := match c with
  | .commitment => s.reg 10#5 = l.commitment ∧ s.reg 11#5 = l.worker.area
  | .z => s.reg 10#5 = l.z ∧ s.reg 11#5 = l.worker.z
  | .y => s.reg 10#5 = l.y ∧ s.reg 11#5 = l.worker.y
  | .proof => s.reg 10#5 = l.proof ∧ s.reg 11#5 = l.worker.proof
  | .verify => s.reg 10#5 = l.worker.setup ∧ s.reg 11#5 = l.worker.area ∧ s.reg 12#5 = l.valid

theorem Before.at_call (h : Before l v base a s c) :
    (arguments c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (h : Before l v base a s c) :
    parameters l c (arguments c s) := by

  obtain ⟨_,⟨_,settings,cm,z,y,proof,valid,work⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  · simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put] at settings cm z y proof valid work ⊢
    exact ⟨cm,congrArg (· + 8#64) work⟩
  · simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put] at settings cm z y proof valid work ⊢
    exact ⟨z,congrArg (· + 288#64) work⟩
  · simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put] at settings cm z y proof valid work ⊢
    exact ⟨y,congrArg (· + 320#64) work⟩
  · simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put] at settings cm z y proof valid work ⊢
    exact ⟨proof,congrArg (· + 144#64) work⟩
  · simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put] at settings cm z y proof valid work ⊢
    exact ⟨congrArg (· + 1179936#64) settings,work,valid⟩

theorem Before.registers (h : Before l v base a s c) :
    Registers l (stack a) (arguments c s) false := by
  obtain ⟨_,⟨sp,settings,cm,z,y,proof,valid,work⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work

  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [arguments,CPU.reg,CPU.put] at sp settings cm z y proof valid work ⊢
  all_goals first | assumption | exact congrArg (· + 8#64) work

#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
