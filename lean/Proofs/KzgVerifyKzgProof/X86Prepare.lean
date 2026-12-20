import Proofs.KzgVerifyKzgProof.X86State

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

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
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)


theorem Before.output (p : Entry l v base fast auth a) (h : Before l v base a s c) :
    s.mem.readSize .q (s.regs.get .rsp + 64) = l.valid := by
  let arg : Region := ⟨a.regs.get .rsp + 8#64,8⟩
  have kept : Unchanged (memory a) (memory s) arg :=
    fun x hit => h.step.trail.frame x (fun j => p.link.argStack x ⟨j,hit⟩)
      (fun j => p.link.argScratch x ⟨j,hit⟩) (fun j => p.link.argOut x ⟨j,hit⟩)
  have word := BlsPairingCheck.keep_word kept p.link.argument
  unfold memory at word
  rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at word
  have addr : s.regs.get .rsp + 64 = a.regs.get .rsp + 8#64 := by
    rw [h.regs.sp]
    unfold stack Stack.body
    bv_omega
  rw [addr,word,p.regs.valid]

def parameters (l : Layout) (c : Phase) (s : Cpu) : Prop := match c with
  | .commitment => s.regs.get .rdi = l.commitment ∧ s.regs.get .rsi = l.worker.area
  | .z => s.regs.get .rdi = l.z ∧ s.regs.get .rsi = l.worker.z
  | .y => s.regs.get .rdi = l.y ∧ s.regs.get .rsi = l.worker.y
  | .proof => s.regs.get .rdi = l.proof ∧ s.regs.get .rsi = l.worker.proof
  | .verify => s.regs.get .rdi = l.worker.setup ∧ s.regs.get .rsi = l.worker.area ∧ s.regs.get .rdx = l.valid

theorem Before.at_call (h : Before l v base a s c) :
    (arguments c s).rip = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arguments,h.pc,BitVec.add_assoc] <;> rfl

theorem Before.parameters (p : Entry l v base fast auth a) (h : Before l v base a s c) :
    parameters l c (arguments c s) := by
  have out := h.output p

  obtain ⟨_,⟨_,settings,cm,z,y,proof,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  · exact ⟨cm,congrArg (· + 8#64) work⟩
  · exact ⟨z,congrArg (· + 288#64) work⟩
  · exact ⟨y,congrArg (· + 320#64) work⟩
  · exact ⟨proof,congrArg (· + 144#64) work⟩
  · simp (config := {decide := true}) [arguments,parameters,Regs.get_set_ne]
    exact ⟨congrArg (· + 1179936#64) settings,work,out⟩

theorem Before.registers (h : Before l v base a s c) :
    Registers l (stack a) (arguments c s) false := by
  obtain ⟨_,⟨sp,settings,cm,z,y,proof,work,live⟩,_,_⟩ := h
  cases c <;> simp (config := {decide := true}) at work
  all_goals constructor <;> simp (config := {decide := true}) [arguments,Regs.get_set_ne,sp,settings,cm,z,y,proof,work,live]
  all_goals rfl

#print axioms Before.output
#print axioms Before.at_call
#print axioms Before.parameters
#print axioms Before.registers

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
