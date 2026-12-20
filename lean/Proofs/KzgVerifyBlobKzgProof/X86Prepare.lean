import Proofs.KzgVerifyBlobKzgProof.X86State

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)


def parameters (l : Layout) (base : Address) (c : Phase) (s : Cpu) : Prop := match c with
  | .commitment => s.regs.get .rdi = l.commitment ∧ s.regs.get .rsi = l.worker.area
  | .parse => s.regs.get .rdi = l.blob ∧ s.regs.get .rsi = base + 8576#64 ∧ s.regs.get .rdx = l.poly.base
  | .proof => s.regs.get .rdi = l.proof ∧ s.regs.get .rsi = l.worker.proof
  | .verify => s.regs.get .rdi = l.worker.setup ∧ s.regs.get .rsi = l.worker.area ∧ s.regs.get .rdx = l.valid

theorem Before.at_call (h : Before l v base a s c) :
    (arguments c s).rip = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (h : Before l v base a s c) :
    parameters l base c (arguments c s) := by
  obtain ⟨pc,⟨sp,settings,blob,cm,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals simp (config := {decide := true}) [parameters,arguments,Regs.get_set_ne,pc,argPC,BitVec.add_assoc]
  · exact ⟨cm,congrArg (· + 131080#64) work⟩
  · exact ⟨blob,work⟩
  · refine ⟨proof,?_⟩
    rw [work]
    simp only [Layout.poly,Layout.worker,VerifyImpl.Layout.proof,BitVec.add_assoc]
    rfl
  · refine ⟨congrArg (· + 1179936#64) settings,?_,valid⟩
    rw [work]
    simp only [Layout.poly,Layout.worker,BitVec.add_assoc]
    rfl

theorem Before.registers (h : Before l v base a s c) :
    Registers l (stack a) (arguments c s) false := by

  obtain ⟨_,⟨sp,settings,blob,cm,proof,valid,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals constructor <;> simp (config := {decide := true}) [arguments,Regs.get_set_ne,sp,settings,blob,cm,proof,valid,work,live]
  all_goals rfl

#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
