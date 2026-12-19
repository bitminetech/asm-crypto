import Proofs.BlsMillerLoop.RISCVPorts
import Proofs.BlsMillerLoop.RISCVFragments
import Proofs.BlsFp12CyclotomicPow.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step)

structure Pointers (b : Buffers) (s : Crypto.RISCV64.CPU) : Prop where
  acc : s.reg 9 = b.f
  work : s.reg 20 = b.work

structure Prepared (s t : Crypto.RISCV64.CPU) (len : Word) : Prop where
  pc : t.pc = s.pc + len
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  reg0 : t.reg 9 = s.reg 9
  reg1 : t.reg 20 = s.reg 20
  reg2 : t.reg 23 = s.reg 23
  reg3 : t.reg 18 = s.reg 18
  reg4 : t.reg 19 = s.reg 19
  reg5 : t.reg 21 = s.reg 21
  reg6 : t.reg 22 = s.reg 22
  reg7 : t.reg 24 = s.reg 24
  reg8 : t.reg 25 = s.reg 25
  reg9 : t.reg 3 = s.reg 3
  reg10 : t.reg 4 = s.reg 4
  reg11 : t.reg 8 = s.reg 8
  reg12 : t.reg 26 = s.reg 26
  reg13 : t.reg 27 = s.reg 27

variable {s : Crypto.RISCV64.CPU} {b : Buffers} {i : Nat}

theorem prepare_double (h : Pointers b s) (row : s.reg 23 = b.row i) (dst : s.reg 10 = b.row i + 288#64) :
    let t := execute (stepArgs false) s
    Prepared s t 6#64 ∧ DoubleArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp only [← row] at dst
  all_goals simp (config := {decide := true}) [stepArgs,execute,scalar_step,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,← row,← work,BitVec.add_assoc]
  exact dst

theorem prepare_add (h : Pointers b s) (row : s.reg 23 = b.row i) (dst : s.reg 10 = b.row i + 288#64) :
    let t := execute (stepArgs true) s
    Prepared s t 8#64 ∧ AddArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp only [← row] at dst
  all_goals simp (config := {decide := true}) [stepArgs,execute,scalar_step,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,← row,← work,BitVec.add_assoc]
  exact dst

theorem prepare_square (h : Pointers b s) :
    let t := execute (squareArgs) s
    Prepared s t 4#64 ∧ (t.reg 10 = b.f ∧ t.reg 11 = b.work) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [squareArgs,execute,scalar_step,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,← acc,← work,BitVec.add_assoc]

theorem prepare_multiply (h : Pointers b s) :
    let t := execute (mulArgs) s
    Prepared s t 8#64 ∧ (t.reg 10 = b.f ∧ t.reg 11 = b.work ∧ t.reg 12 = b.temp) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [mulArgs,squareArgs,execute,scalar_step,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,Buffers.temp,← acc,← work,BitVec.add_assoc]

#print axioms prepare_double
#print axioms prepare_add
#print axioms prepare_square
#print axioms prepare_multiply

end Crypto.BlsMillerLoop.RISCV64
