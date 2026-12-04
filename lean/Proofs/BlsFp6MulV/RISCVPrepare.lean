import Proofs.BlsFp6MulV.RISCVCode
import Proofs.BlsFp2MulNr.RISCVEqual

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance reg_zero memory_advance memory_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core run_append)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack scalar savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 50000

def input (s : CPU) : Addr := s.reg 11#5
def output (s : CPU) : Addr := s.reg 10#5
def temporary (s : CPU) : Addr := s.reg 2#5 - 208#64
def frameAddress (s : CPU) : Addr := s.reg 2#5 - 112#64
def frameMemory (s : CPU) := writeWords s.mem (frameAddress s) (fun i => s.reg (frameSlot i).register) 13
def entered (s : CPU) := runDecoded prepare s
def child (s : CPU) := call.step (entered s)
def afterChild (s : CPU) := Crypto.BlsFp2MulNr.RISCV64.complete (child s)
def calleeAddr (s : CPU) := s.pc + BitVec.ofInt 64 riscvCalleeDelta

private def cursorSetup : List Op := [
  .core (scalar (.add 9 0 10) 2), .core (scalar (.add 18 0 11) 2),
  .core (scalar (.add 10 0 2) 2), .core (scalar (.addi 11 18 192) 4)]

structure Entered (s : CPU) : Prop where
  source : input (entered s) = input s + 192#64
  target : output (entered s) = temporary s
  srcSaved : (entered s).reg 18#5 = input s
  dstSaved : (entered s).reg 9#5 = output s
  stack : (entered s).reg 2#5 = temporary s
  pc : (entered s).pc = s.pc + 38#64
  memory : (entered s).mem = frameMemory s

private theorem cursor_effect (s : CPU) :
    let out := runDecoded cursorSetup s
    input out = input s + 192#64 ∧ output out = s.reg 2#5 ∧
    out.reg 18#5 = input s ∧ out.reg 9#5 = output s ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 10#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [cursorSetup, runDecoded, input, output, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem entered_effect (s : CPU) : Entered s := by
  let f := Crypto.Poly1305.RISCV64.execute (callerEnter 96) s
  have split : entered s = runDecoded cursorSetup f := by
    unfold entered
    change runDecoded ((callerEnter 96).map Op.core ++ cursorSetup) s = _
    rw [run_append, run_core]
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 96
  have before (r : Reg) (other : r ≠ 2#5) : f.reg r = s.reg r := by
    change f.regs = _ at regs
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 96)).reg r = s.reg r
    simp only [reg_put, if_neg other]
    split
    · rename_i isZero
      rw [isZero, reg_zero]
    · rfl
  obtain ⟨src, dst, savedSrc, savedDst, sp, time, bytes⟩ := cursor_effect f
  have frameSp : f.reg 2#5 = temporary s := by
    change Crypto.RISCV64.CPU.reg f 2#5 = _
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 96)).reg 2#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl]
    rfl
  constructor <;> rw [split]
  · exact src.trans (congrArg (· + 192#64) (before 11#5 (by decide)))
  · exact dst.trans frameSp
  · exact savedSrc.trans (before 11#5 (by decide))
  · exact savedDst.trans (before 10#5 (by decide))
  · exact sp.trans frameSp
  · rw [time, pc, BitVec.add_assoc]
    rfl
  · exact bytes.trans (by simpa only [frameMemory, frameAddress, savedBase] using mem)

private theorem call_state (t : CPU) :
    call.step t =
      { (t.put 1#5 (t.pc + 4#64)) with pc := t.pc + BitVec.ofInt 64 (riscvCalleeDelta - riscvCallOffset) } := by
  simp [call, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

theorem child_pc (s : CPU) (p : Entered s) : (child s).pc = calleeAddr s := by
  rw [child, call_state]
  change (entered s).pc + BitVec.ofInt 64 (riscvCalleeDelta - riscvCallOffset) = _
  rw [p.pc, calleeAddr, BitVec.add_assoc]
  rfl

private theorem call_projection (t : CPU) (r : Reg) :
    (call.step t).reg r = (t.put 1#5 (t.pc + 4#64)).reg r := by
  simp only [call_state, CPU.reg]

theorem child_link (s : CPU) (p : Entered s) : (child s).reg 1#5 = s.pc + 42#64 := by
  rw [child, call_projection, reg_put, if_neg (by decide), if_pos rfl, p.pc, BitVec.add_assoc]
  rfl

theorem child_reg (s : CPU) (r : Reg) (other : r ≠ 1#5) : (child s).reg r = (entered s).reg r := by
  rw [child, call_projection]
  simp only [reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, reg_zero]
  · rfl

private theorem call_mem (t : CPU) : (call.step t).mem = t.mem := by
  simp only [call_state, Crypto.RISCV64.memory_put]

theorem child_mem (s : CPU) (p : Entered s) :
    (child s).mem = frameMemory s :=
  Eq.trans (call_mem (entered s)) p.memory


end Crypto.BlsFp6MulV.RISCV64
