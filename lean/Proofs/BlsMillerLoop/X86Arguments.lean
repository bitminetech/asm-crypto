import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsMillerLoop.X86Ports
import Proofs.BlsMillerLoop.X86Code

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)

private theorem move_effect (s : Cpu) (d a : GPR) (live : s.ms = none) :
    X86.step (move d a) s = {s with regs := s.regs.set d (s.regs.get a), rip := s.rip + 3#64} :=
  Crypto.BlsFp2Neg.X86_64.move_effect s d a live

structure Pointers (b : Buffers) (s : X86.Cpu) : Prop where
  acc : s.regs.get .rbx = b.f
  work : s.regs.get .r13 = b.work

structure Prepared (s t : X86.Cpu) (len : Word) : Prop where
  pc : t.rip = s.rip + len
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  reg0 : t.regs.get .rbx = s.regs.get .rbx
  reg1 : t.regs.get .r13 = s.regs.get .r13
  reg2 : t.regs.get .r15 = s.regs.get .r15
  reg3 : t.regs.get .rbp = s.regs.get .rbp
  reg4 : t.regs.get .r12 = s.regs.get .r12
  reg5 : t.regs.get .r14 = s.regs.get .r14

variable {s : X86.Cpu} {b : Buffers} {i : Nat}

theorem prepare_double (h : Pointers b s) (row : s.regs.get .r15 = b.row i) (live : s.ms = none) :
    let t := execute (stepArgs false) s
    Prepared s t 17#64 ∧ DoubleArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  have shape : execute (stepArgs false) s =
      {s with regs := (((s.regs.set .rdi (s.regs.get .r15 + 288#64)).set .rsi (s.regs.get .r15 + 192#64)).set .rdx (s.regs.get .r13))
              rip := s.rip + 17#64} := by
    simp (config := {decide := true}) [stepArgs,move_effect,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Regs.get_set_ne,BitVec.add_assoc]
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,live,← row,← work]

theorem prepare_add (h : Pointers b s) (row : s.regs.get .r15 = b.row i) (live : s.ms = none) :
    let t := execute (stepArgs true) s
    Prepared s t 20#64 ∧ AddArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  have shape : execute (stepArgs true) s =
      {s with regs := ((((s.regs.set .rdi (s.regs.get .r15 + 288#64)).set .rsi (s.regs.get .r15)).set .rdx (s.regs.get .r15 + 192#64)).set .rcx (s.regs.get .r13))
              rip := s.rip + 20#64} := by
    simp (config := {decide := true}) [stepArgs,move_effect,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Regs.get_set_ne,BitVec.add_assoc]
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,live,← row,← work]

theorem prepare_square (h : Pointers b s) (live : s.ms = none) :
    let t := execute (squareArgs) s
    Prepared s t 7#64 ∧ (t.regs.get .rdi = b.f ∧ t.regs.get .rsi = b.work) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  have shape : execute squareArgs s =
      {s with regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .r13))
              rip := s.rip + 7#64} := by
    simp (config := {decide := true}) [squareArgs,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Regs.get_set_ne,BitVec.add_assoc]
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,live,← acc,← work]

theorem prepare_multiply (h : Pointers b s) (live : s.ms = none) :
    let t := execute (mulArgs) s
    Prepared s t 14#64 ∧ (t.regs.get .rdi = b.f ∧ t.regs.get .rsi = b.work ∧ t.regs.get .rdx = b.temp) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  have shape : execute mulArgs s =
      {s with regs := (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .r13)).set .rdx (s.regs.get .r13 + 288#64))
              rip := s.rip + 14#64} := by
    simp (config := {decide := true}) [mulArgs,squareArgs,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Regs.get_set_ne,BitVec.add_assoc]
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,live,← acc,← work,Buffers.temp]

#print axioms prepare_double
#print axioms prepare_add
#print axioms prepare_square
#print axioms prepare_multiply

end Crypto.BlsMillerLoop.X86_64
