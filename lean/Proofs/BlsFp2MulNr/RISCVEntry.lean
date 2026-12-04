import Proofs.BlsFp2MulNr.RISCVCode
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 18000

def input (s : CPU) : Addr := s.reg 11#5
def output (s : CPU) : Addr := s.reg 10#5
def temporary (s : CPU) : Addr := s.reg 2#5 - 160#64
def frameMemory (s : CPU) := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

inductive CallSite
  | difference
  | sum

def CallSite.offset : CallSite → Nat
  | .difference => riscvSubCallOffset
  | .sum => riscvAddCallOffset

def CallSite.delta : CallSite → Int
  | .difference => riscvSubDelta
  | .sum => riscvAddDelta

def CallSite.op : CallSite → Op
  | .difference => subtractCall
  | .sum => additionCall

def CallSite.callee (site : CallSite) (base : Addr) : Addr := base + BitVec.ofInt 64 site.delta

theorem call_state (site : CallSite) (s : CPU) :
    site.op.step s = { (s.put 1#5 (s.pc + 4#64)) with pc := s.pc + BitVec.ofInt 64 (site.delta - site.offset) } := by
  cases site <;> rfl

theorem call_link (site : CallSite) (s : CPU) : (site.op.step s).reg 1#5 = s.pc + 4#64 := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  rw [reg_put, if_neg (by decide), if_pos rfl]

theorem call_register (site : CallSite) (s : CPU) (r : Reg) (other : r ≠ 1#5) :
    (site.op.step s).reg r = s.reg r := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, reg_zero]
  · rfl

theorem call_pc (site : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : (site.op.step s).pc = site.callee base := by
  rw [call_state, CallSite.callee]
  cases site <;> (change s.pc + _ = _; rw [pc, BitVec.add_assoc]; rfl)

theorem call_memory (site : CallSite) (s : CPU) : (site.op.step s).mem = s.mem := by
  simp only [call_state, Crypto.RISCV64.memory_put]

private def setupSub : List Op := [
  .core (scalar (.add 9 0 10) 2), .core (scalar (.add 18 0 11) 2), .core (scalar (.add 10 0 2) 2),
  .core (scalar (.add 11 0 18) 2), .core (scalar (.addi 12 18 48) 4)]

structure Prepared (s t : CPU) : Prop where
  left : input t = input s
  right : t.reg 12#5 = input s + 48#64
  target : output t = temporary s
  savedDst : t.reg 9#5 = output s
  savedSrc : t.reg 18#5 = input s
  stack : t.reg 2#5 = temporary s
  pc : t.pc = s.pc + 40#64
  memory : t.mem = frameMemory s

private theorem setup (s : CPU) :
    let out := runDecoded setupSub s
    input out = input s ∧ out.reg 12#5 = input s + 48#64 ∧ output out = s.reg 2#5 ∧
    out.reg 9#5 = output s ∧ out.reg 18#5 = input s ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = s.pc + 12#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [setupSub, runDecoded, input, output, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem prepared (s : CPU) : Prepared s (runDecoded beforeSub s) := by
  let f := Crypto.Poly1305.RISCV64.execute (callerEnter 48) s
  have stage : runDecoded beforeSub s = runDecoded setupSub f := by
    change runDecoded ((callerEnter 48).map Op.core ++ setupSub) s = _
    rw [run_append, run_core]
  obtain ⟨regs, pc, memory⟩ := caller_enter_execution s 48
  have kept (r : Reg) (other : r ≠ 2#5) : f.reg r = s.reg r := by
    have registers : f.regs = (s.put 2#5 (reservedStack s 48)).regs := regs
    calc
      _ = (s.put 2#5 (reservedStack s 48)).reg r := by simp only [CPU.reg, registers]
      _ = _ := by
        simp only [reg_put, if_neg other]
        split
        · rename_i zero
          rw [zero, reg_zero]
        · rfl
  have sp : f.reg 2#5 = temporary s := by
    change f.regs = _ at regs
    unfold CPU.reg
    rw [regs]
    change (s.put 2#5 (temporary s)).reg 2#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl]
  obtain ⟨left, right, dst, savedD, savedS, stk, time, mem⟩ := setup f
  constructor <;> rw [stage]
  · exact left.trans (kept 11#5 (by decide))
  · exact right.trans (congrArg (· + 48#64) (kept 11#5 (by decide)))
  · exact dst.trans sp
  · exact savedD.trans (kept 10#5 (by decide))
  · exact savedS.trans (kept 11#5 (by decide))
  · exact stk.trans sp
  · rw [time, pc, BitVec.add_assoc]
    rfl
  · exact mem.trans memory

structure SumArgs (s t : CPU) : Prop where
  left : input t = s.reg 18#5
  right : t.reg 12#5 = s.reg 18#5 + 48#64
  target : output t = s.reg 9#5 + 48#64
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.pc + 10#64
  memory : t.mem = s.mem

theorem sum_args (s : CPU) : SumArgs s (runDecoded beforeAdd s) := by
  constructor <;> simp (config := {decide := true}) [beforeAdd, runDecoded, input, output, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

end Crypto.BlsFp2MulNr.RISCV64
