import Proofs.KzgVerifyBlobKzgProof.RISCVState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)


def parameters (l : Layout) (base : Address) (c : Phase) (s : CPU) : Prop := match c with
  | .commitment => s.reg 10#5 = l.commitment ∧ s.reg 11#5 = l.worker.area
  | .parse => s.reg 10 = l.blob ∧ s.reg 11 = base + 5400#64 ∧ s.reg 12 = l.poly.base
  | .proof => s.reg 10#5 = l.proof ∧ s.reg 11#5 = l.worker.proof
  | .verify => s.reg 10#5 = l.worker.setup ∧ s.reg 11#5 = l.worker.area ∧ s.reg 12#5 = l.valid

theorem Before.at_call (h : Before l v base a s c) :
    (arguments c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (h : Before l v base a s c) :
    parameters l base c (arguments c s) := by
  obtain ⟨pc,⟨sp,settings,blob,cm,proof,valid,work⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals simp (config := {decide := true}) [parameters,arguments,CPU.reg,CPU.put,pc,argPC,BitVec.add_assoc] at sp settings blob cm proof valid work ⊢
  · exact ⟨cm,congrArg (· + 131080#64) work⟩
  · exact ⟨blob,work.2⟩
  · exact ⟨proof,congrArg (· + 144#64) work.1⟩
  · exact ⟨congrArg (· + 1179936#64) settings,work.1,valid⟩

theorem Before.registers (h : Before l v base a s c) :
    Registers l (stack a) (arguments c s) false := by

  obtain ⟨_,⟨sp,settings,blob,cm,proof,valid,work⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [arguments,CPU.reg,CPU.put] at sp settings blob cm proof valid work ⊢
  all_goals first | assumption | exact ⟨congrArg (· + 131080#64) work,congrArg (· + 8#64) work⟩

#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
