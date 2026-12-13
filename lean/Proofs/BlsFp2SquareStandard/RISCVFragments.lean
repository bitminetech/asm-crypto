import Proofs.BlsFp2SquareStandard.RISCVLinked
import Proofs.BlsFp2SquareStandard.RISCVEntry

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.BlsFp2SquareStandard.Image (riscvInstructions)
open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core observations)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution reservedStack savedBase scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def capturePointers : List Op := [move 9 11, move 18 10]

def spillMemory (s : CPU) : Arm64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

structure Captured (s t : CPU) : Prop where
  result : t.reg 9 = s.reg 11
  left : t.reg 18 = s.reg 10
  stack : t.reg 2 = s.reg 2 - 304#64
  pc : t.pc = s.pc + 32#64
  memory : t.mem = spillMemory s

private theorem take_pointers (s : CPU) :
    let out := runDecoded capturePointers s
    out.reg 9 = s.reg 11 ∧ out.reg 18 = s.reg 10 ∧
      out.reg 2 = s.reg 2 ∧ out.pc = s.pc + 4#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [capturePointers, move, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put,
    CPU.advance, BitVec.add_assoc]

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute runDecoded

set_option maxHeartbeats 1600000 in
theorem captured (s : CPU) : Captured s (runDecoded capture s) := by
  let saved := Crypto.Poly1305.RISCV64.execute (callerEnter 192) s
  have parts : capture = (callerEnter 192).map Op.core ++ capturePointers := rfl
  have run : runDecoded capture s = runDecoded capturePointers saved := by
    rw [parts, run_append, run_core]
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 192
  let reserved := s.put 2#5 (reservedStack s 192)
  have regs : saved.regs = reserved.regs := regs
  have regEq (r : Reg) : saved.reg r = reserved.reg r := by
    change (if r = 0 then 0 else saved.regs[r.toNat]) = (if r = 0 then 0 else reserved.regs[r.toNat])
    rw [regs]
  have kept (r : Reg) (other : r ≠ 2#5) : saved.reg r = s.reg r := by
    rw [regEq]
    change (s.put 2#5 (reservedStack s 192)).reg r = _
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · simp only [reg_put, if_neg zero, if_neg other]
  have sp : saved.reg 2 = s.reg 2 - 304#64 := by
    rw [regEq]
    change (s.put 2#5 (reservedStack s 192)).reg 2#5 = reservedStack s 192
    simp
  obtain ⟨dst, left, stack, advance, memory⟩ := take_pointers saved
  rw [run]
  refine ⟨dst.trans (kept 11 (by decide)), left.trans (kept 10 (by decide)),
    stack.trans sp, ?_, memory.trans mem⟩
  rw [advance]
  change (Crypto.Poly1305.RISCV64.execute (callerEnter 192) s).pc + 4#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

def prepareOffset : Site → Nat
  | .sum => 32 | .difference => 44 | .cross => 56 | .real => 68 | .imaginary => 78

set_option maxRecDepth 16000 in
theorem call_fragments (site : Site) :
    checkFragment riscvInstructions (prepareOffset site) (arguments site) = true ∧
    checkFragment riscvInstructions site.rvOffset [riscvOp site] = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 16000 in
theorem wrapper_fragments :
    checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 90 ((callerLeave 192).map .core) = true := by
  decide +kernel

end Crypto.BlsFp2SquareStandard.RISCV64
