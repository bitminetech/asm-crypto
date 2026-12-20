import Proofs.KzgVerifyBlobKzgProof.X86ParseTest
import Proofs.KzgVerifyBlobKzgProof.X86CalcReplay
import Proofs.KzgVerifyBlobKzgProof.X86Annotate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open Wrapper.Follow
variable {c : Calculation}

def requiredHeader : Calculation → Address
  | .challenge => 131240
  | .evaluate => 393216

def calcParameters (l : Layout) (c : Calculation) (s : Cpu) : Prop :=
  s.regs.get .rdx = l.temp.base ∧
  match c with
  | .challenge => s.regs.get .rdi = l.blob ∧ s.regs.get .rsi = l.commitment ∧ s.regs.get .rcx = l.worker.z
  | .evaluate => s.regs.get .rdi = l.worker.z ∧ s.regs.get .rsi = l.poly.base ∧ s.regs.get .rcx = l.worker.y

structure Calculate (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Calculation) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  cm : Commitment l v (memory s)
  poly : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)

theorem ForChallenge.calculate (h : ForChallenge l v base a s) :
    Calculate l v base a s .challenge :=
  ⟨h.pc,h.regs,h.step,h.commitment,h.poly,by intro eq;cases eq⟩

variable (h : Calculate l v base a s c)

include h in
theorem Calculate.temp : s.regs.get .r14 + 138240#64 = l.temp.base := by
  rw [h.regs.work]
  simp only [Layout.poly,Layout.temp,BitVec.add_assoc]
  rfl

include h in
theorem Calculate.at_call :
    (arranged c s).rip = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arranged,h.pc,BitVec.add_assoc] <;> rfl

include h in
theorem Calculate.registers : Registers l (stack a) (arranged c s) false := by
  obtain ⟨sp,settings,blob,cm,proof,valid,work,live⟩ := h.regs
  simp at work
  cases c <;> constructor
  all_goals simp (config := {decide := true}) [arranged,Regs.get_set_ne] at *
  all_goals assumption

include h in
theorem Calculate.actual : calcParameters l c (arranged c s) := by

  have poly : s.regs.get .r14 = l.poly.base := h.regs.work
  have z : s.regs.get .r14 + 131360#64 = l.worker.z := by
    rw [poly]
    simp only [Layout.poly,Layout.worker,VerifyImpl.Layout.z,BitVec.add_assoc]
    rfl
  have y : s.regs.get .r14 + 131392#64 = l.worker.y := by
    rw [poly]
    simp only [Layout.poly,Layout.worker,VerifyImpl.Layout.y,BitVec.add_assoc]
    rfl
  have temp := h.temp
  have blob := h.regs.blob
  have cm := h.regs.commitment
  cases c <;> simp (config := {decide := true}) [calcParameters,arranged,Regs.get_set_ne] at blob cm poly z y temp ⊢
  · exact ⟨temp,blob,cm,z⟩
  · exact ⟨temp,z,poly,y⟩

include h in
theorem Calculate.header (p : Entry l v base fast auth a) :
    Annotated l (memory s) (memory (arranged c s)) (requiredHeader c) := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have e (n : Address) := write_annotation w s.mem n
  have eq : ∀ n : Address, Annotated l (memory s)
      (byteView (s.mem.writeSize .q (s.regs.get .r14 + 138240#64) n)) n := by
    intro n
    rw [h.temp]
    exact e n
  cases c <;> exact eq _

#print axioms ForChallenge.calculate
#print axioms Calculate.temp
#print axioms Calculate.at_call
#print axioms Calculate.registers
#print axioms Calculate.actual
#print axioms Calculate.header

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
