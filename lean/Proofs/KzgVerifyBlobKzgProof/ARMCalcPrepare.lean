import Proofs.KzgVerifyBlobKzgProof.ARMParseTest
import Proofs.KzgVerifyBlobKzgProof.ARMCalcReplay
import Proofs.KzgVerifyBlobKzgProof.Annotate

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


open Wrapper.Follow
variable {c : Calculation}

def arranged (c : Calculation) (s : State) := stored (Wrapper.Follow.sized c (prefixed c s))

def requiredHeader : Calculation → Address
  | .challenge => 131240
  | .evaluate => 393216

def calcParameters (l : Layout) (c : Calculation) (s : State) : Prop :=
  s.readReg64 .x2 = l.temp.base ∧
  match c with
  | .challenge => s.readReg64 .x0 = l.blob ∧ s.readReg64 .x1 = l.commitment ∧ s.readReg64 .x3 = l.worker.z
  | .evaluate => s.readReg64 .x0 = l.worker.z ∧ s.readReg64 .x1 = l.poly.base ∧ s.readReg64 .x3 = l.worker.y

structure Calculate (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argPC c)
  regs : Registers l (stack a) s false
  step : Progress l v fast a s
  cm : Commitment l v (memory s)
  poly : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)

theorem ForChallenge.calculate (h : ForChallenge l v base fast a s) :
    Calculate l v base fast a s .challenge :=
  ⟨h.pc,h.regs,h.step,h.commitment,h.poly,by intro eq;cases eq⟩

variable (h : Calculate l v base fast a s c)

include h in
theorem Calculate.temp : s.readReg64 .x25 + 138240#64 = l.temp.base := by
  rw [h.regs.work.2]
  simp only [Layout.poly,Layout.temp,BitVec.add_assoc]
  rfl

include h in
theorem Calculate.at_call :
    (arranged c s).pc = base + BitVec.ofNat 64 (callPC c) := by
  have eq : (arranged c s).pc = s.pc + 20#64 + 4#64 + 4#64 := by cases c <;> rfl
  simp only [eq,h.pc,BitVec.add_assoc]
  cases c <;> rfl

include h in
theorem Calculate.registers : Registers l (stack a) (arranged c s) false := by
  obtain ⟨sp,settings,blob,cm,proof,valid,work,live⟩ := h.regs
  simp at work
  cases c <;> constructor
  all_goals simp (config := {decide := true}) [arranged,stored,Wrapper.Follow.sized,prefixed,Arm64.State.setPC,
    Arm64.State.setMem,Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.write,Arm64.RegFile.read] at *
  all_goals assumption

include h in
theorem Calculate.actual : calcParameters l c (arranged c s) := by

  have area := h.regs.work.1
  have temp := h.temp
  have blob := h.regs.blob
  have cm := h.regs.commitment
  have poly := h.regs.work.2
  cases c <;> simp (config := {decide := true}) [calcParameters,arranged,stored,Wrapper.Follow.sized,prefixed,
    Arm64.State.setPC,Arm64.State.setMem,Arm64.State.readReg64,Arm64.State.writeReg64,
    Arm64.RegFile.write,Arm64.RegFile.read] at blob cm area poly temp ⊢
  all_goals rw [area]
  · exact ⟨temp,blob,cm,rfl⟩
  · exact ⟨temp,rfl,poly,rfl⟩

include h in
theorem Calculate.header (p : Entry l v base a) :
    Annotated l (memory s) (memory (arranged c s)) (requiredHeader c) := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have e (n : Address) := annotate w (memory s) n
  have eq : ∀ n : Address, Annotated l (memory s)
      ((memory s).write64 (s.readReg64 .x25 + 138240#64) n) n := by
    intro n
    rw [h.temp]
    exact e n
  cases c <;> simp (config := {decide := true}) [arranged,stored,Wrapper.Follow.sized,prefixed,memory,
    Arm64.State.setPC,Arm64.State.setMem,Arm64.State.readReg64,Arm64.State.writeReg64,
    Arm64.RegFile.write,Arm64.RegFile.read,requiredHeader] at eq ⊢
  all_goals exact eq _

#print axioms ForChallenge.calculate
#print axioms Calculate.temp
#print axioms Calculate.at_call
#print axioms Calculate.registers
#print axioms Calculate.actual
#print axioms Calculate.header

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
