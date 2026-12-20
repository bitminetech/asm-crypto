import Proofs.KzgVerifyBlobKzgProof.RISCVParseTest
import Proofs.KzgVerifyBlobKzgProof.RISCVCalcReplay
import Proofs.KzgVerifyBlobKzgProof.Annotate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open Wrapper.Follow
variable {c : Calculation}

def requiredHeader : Calculation → Address
  | .challenge => 131240
  | .evaluate => 393216

def calcParameters (l : Layout) (c : Calculation) (s : CPU) : Prop :=
  s.reg 12 = l.temp.base ∧
  match c with
  | .challenge => s.reg 10 = l.blob ∧ s.reg 11 = l.commitment ∧ s.reg 13 = l.worker.z
  | .evaluate => s.reg 10 = l.worker.z ∧ s.reg 11 = l.poly.base ∧ s.reg 13 = l.worker.y

structure Calculate (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argPC c)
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
theorem Calculate.temp : s.reg 23 + 138240#64 = l.temp.base := by
  rw [h.regs.work.2]
  simp only [Layout.poly,Layout.temp,BitVec.add_assoc]
  rfl

include h in
theorem Calculate.at_call :
    (arranged c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  cases c <;> simp only [arranged,CPU.advance,CPU.write,CPU.put,h.pc,BitVec.add_assoc] <;> rfl

include h in
theorem Calculate.registers : Registers l (stack a) (arranged c s) false := by
  obtain ⟨sp,settings,blob,cm,proof,valid,work⟩ := h.regs
  simp at work
  cases c <;> constructor
  all_goals simp (config := {decide := true}) [arranged,CPU.reg,CPU.put,CPU.advance,CPU.write] at *
  all_goals assumption

include h in
theorem Calculate.actual : calcParameters l c (arranged c s) := by

  have area : s.reg 24 = l.worker.area := h.regs.work.1
  have temp := h.temp
  have blob := h.regs.blob
  have cm := h.regs.commitment
  have poly := h.regs.work.2
  cases c <;> simp (config := {decide := true}) [calcParameters,arranged,CPU.reg,CPU.put,CPU.advance,CPU.write] at blob cm poly area temp ⊢
  all_goals rw [area]
  · exact ⟨temp,blob,cm,rfl⟩
  · exact ⟨temp,rfl,poly,rfl⟩

include h in
theorem Calculate.header (p : Entry l v base a) :
    Annotated l (memory s) (memory (arranged c s)) (requiredHeader c) := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have e (n : Address) := annotate w (memory s) n
  have eq : ∀ n : Address, Annotated l (memory s)
      ((memory s).write64 (s.reg 23 + 138240#64) n) n := by
    intro n
    rw [h.temp]
    exact e n
  cases c <;> simp only [arranged,memory,CPU.write] <;> exact eq _

#print axioms ForChallenge.calculate
#print axioms Calculate.temp
#print axioms Calculate.at_call
#print axioms Calculate.registers
#print axioms Calculate.actual
#print axioms Calculate.header

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
