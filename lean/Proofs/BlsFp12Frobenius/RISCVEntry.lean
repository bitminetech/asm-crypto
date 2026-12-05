import Proofs.BlsFp12Frobenius.RISCVWrapper
import Proofs.BlsFp12Frobenius.Memory

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_put reg_zero reg_advance memory_advance memory_put)
open Crypto.Poly1305.RISCV64 (callerEnter reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

def output (s : CPU) := s.reg 10#5
def input (s : CPU) := s.reg 11#5
def scratch (s : CPU) := s.reg 2#5 - 208#64
def powers (base : Addr) := base + BitVec.ofInt 64 riscvPowersDelta
def positions (base : Addr) := base + BitVec.ofInt 64 riscvPositionsDelta

structure Pointers (base : Addr) (initial curr : CPU) (i : Nat) : Prop where
  result : curr.reg 9#5 = output initial
  input : curr.reg 18#5 = RISCV64.input initial
  table : curr.reg 19#5 = powers base
  count : curr.reg 20#5 = BitVec.ofNat 64 i
  work : curr.reg 2#5 = scratch initial

structure Captured (initial curr : CPU) : Prop where
  pointers : Pointers initial.pc initial curr 0
  pc : curr.pc = initial.pc + 42#64
  mem : curr.mem = writeWords initial.mem (savedBase initial) (fun i => initial.reg (frameSlot i).register) 13

theorem run_caller (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    run (ops.map (fun op => .ordinary (.core op))) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih (op.step s)

private theorem frame_captured (s : CPU) :
    let saved := Crypto.Poly1305.RISCV64.execute (callerEnter 96) s
    saved.reg 2#5 = scratch s ∧ saved.reg 10#5 = output s ∧ saved.reg 11#5 = input s := by
  let saved := Crypto.Poly1305.RISCV64.execute (callerEnter 96) s
  obtain ⟨regs, _, _⟩ := Crypto.Poly1305.RISCV64.caller_enter_execution s 96
  change saved.regs = _ at regs
  change saved.reg 2#5 = _ ∧ saved.reg 10#5 = _ ∧ saved.reg 11#5 = _
  have get (r : Reg) : saved.reg r = (s.put 2#5 (reservedStack s 96)).reg r := by
    simp only [Crypto.RISCV64.CPU.reg, regs]
  rw [get 2#5, get 10#5, get 11#5]
  simp (config := {decide := true}) [reg_put, reservedStack, scratch, output, input]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : CPU) : Captured s (run capture s) := by
  rw [capture, run_append, run_caller]
  let save := Crypto.Poly1305.RISCV64.execute (callerEnter 96) s
  obtain ⟨pSp, pA, pB⟩ := frame_captured s
  obtain ⟨_, pc, mem⟩ := Crypto.Poly1305.RISCV64.caller_enter_execution s 96
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [run, scalarOp, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, reg_advance, memory_advance, memory_put,
      output, input, powers, riscvPowersDelta, pSp, pA, pB, pc, mem, BitVec.add_assoc]
  exact reg_zero _

end Crypto.BlsFp12Frobenius.RISCV64
