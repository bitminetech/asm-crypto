import Proofs.BlsFp12Conjugate.RISCVLinked
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance reg_zero memory_advance memory_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core run_append)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack scalar savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 16000

def input (s : CPU) : Addr := s.reg 11#5
def output (s : CPU) : Addr := s.reg 10#5
def outerFrame (s : CPU) : Region := slice (stack s) 224 112
def nestedStack (s : CPU) : Region := slice (stack s) 0 224
def frameMemory (s : CPU) := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

def entered (s : CPU) := runDecoded prepare s
def copied (s : CPU) := runCopy (entered s) 36
def prepared (s : CPU) := runDecoded highArgs (copied s)
def child (s : CPU) := call.step (prepared s)

private def cursorSetup : List Op := [
  .core (scalar (.add 9 0 10) 2), .core (scalar (.add 18 0 11) 2),
  .core (scalar (.add 29 0 18) 2), .core (scalar (.add 30 0 9) 2),
  .core (scalar (.addi 7 0 36) 4)]

structure Entered (s : CPU) : Prop where
  source : source (entered s) = input s
  target : target (entered s) = output s
  srcSaved : (entered s).reg 18#5 = input s
  dstSaved : (entered s).reg 9#5 = output s
  stack : (entered s).reg 2#5 = savedBase s
  pc : (entered s).pc = s.pc + 40#64
  count : (entered s).reg 7#5 = 36#64
  memory : (entered s).mem = frameMemory s

private theorem cursor_effect (s : CPU) :
    let out := runDecoded cursorSetup s
    source out = input s ∧ target out = output s ∧ out.reg 18#5 = input s ∧ out.reg 9#5 = output s ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 12#64 ∧ out.reg 7#5 = 36#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [cursorSetup, runDecoded, source, target, input, output, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem entered_effect (s : CPU) : Entered s := by
  let f := Crypto.Poly1305.RISCV64.execute (callerEnter 0) s
  have split : entered s = runDecoded cursorSetup f := by
    unfold entered
    change runDecoded ((callerEnter 0).map Op.core ++ cursorSetup) s = _
    rw [run_append, run_core]
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 0
  have before (r : Reg) (other : r ≠ 2#5) : f.reg r = s.reg r := by
    change f.regs = _ at regs
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 0)).reg r = s.reg r
    simp only [reg_put, if_neg other]
    split
    · rename_i isZero
      rw [isZero, reg_zero]
    · rfl
  obtain ⟨src, dst, savedSrc, savedDst, sp, time, count, bytes⟩ := cursor_effect f
  have frameSp : f.reg 2#5 = savedBase s := by
    change Crypto.RISCV64.CPU.reg f 2#5 = _
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 0)).reg 2#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl]
    rfl
  constructor <;> rw [split]
  · exact src.trans (before 11#5 (by decide))
  · exact dst.trans (before 10#5 (by decide))
  · exact savedSrc.trans (before 11#5 (by decide))
  · exact savedDst.trans (before 10#5 (by decide))
  · exact sp.trans frameSp
  · rw [time, pc, BitVec.add_assoc]
    rfl
  · exact count
  · exact bytes.trans mem

structure Prepared (s : CPU) : Prop where
  source : input (prepared s) = highAddress (input s)
  target : output (prepared s) = highAddress (output s)
  stack : (prepared s).reg 2#5 = savedBase s
  pc : (prepared s).pc = s.pc + 66#64
  memory : (prepared s).mem = copyWords (frameMemory s) (output s) (input s) 36

private theorem high_effect (t : CPU) :
    let u := runDecoded highArgs t
    input u = highAddress (t.reg 18#5) ∧ output u = highAddress (t.reg 9#5) ∧
    u.reg 2#5 = t.reg 2#5 ∧ u.pc = t.pc + 8#64 ∧ u.mem = t.mem := by
  simp (config := {decide := true}) [highArgs, runDecoded, input, output, highAddress, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 15000 in
theorem prepare_effect (s : CPU) (dst : (destination s).Valid) (src : (left s).Valid)
    (shares : output s = input s ∨ (destination s).Disjoint (left s)) (p : Entered s) : Prepared s := by
  have d : (copiedRegion (target (entered s)) 36).Valid := p.target ▸ low_valid dst
  have r : (copiedRegion (source (entered s)) 36).Valid := p.source ▸ low_valid src
  have shared : target (entered s) = source (entered s) ∨
      (copiedRegion (target (entered s)) 36).Disjoint (copiedRegion (source (entered s)) 36) := by
    rw [p.source, p.target]
    exact shares.imp_right (fun sep addr both => sep addr ⟨held_low both.1, held_low both.2⟩)
  have low : CopyEffect (entered s) (copied s) 36 := copy_prefix_effect _ p.count d r shared _ (by decide)
  obtain ⟨srcHigh, dstHigh, sp, pc, mem⟩ := high_effect (copied s)
  refine ⟨?_, ?_, sp.trans (low.stack.trans p.stack), ?_, mem.trans ?_⟩
  · unfold prepared
    rw [srcHigh, low.srcSaved, p.srcSaved]
  · unfold prepared
    rw [dstHigh, low.dstSaved, p.dstSaved]
  · unfold prepared
    rw [pc, low.pc, if_pos rfl, p.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [low.memory, p.memory, p.target, p.source]

theorem child_pc (s : CPU) (p : Prepared s) : (child s).pc = calleeAddr s := by
  simp [child, call, calleeAddr, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    p.pc, riscvReferenceDelta, BitVec.add_assoc]

private theorem call_state (t : CPU) :
    call.step t =
      { (t.put 1#5 (t.pc + 4#64)) with pc := t.pc + BitVec.ofInt 64 (riscvReferenceDelta - 66) } := by
  simp [call, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

private theorem call_projection (t : CPU) (r : Reg) :
    (call.step t).reg r = (t.put 1#5 (t.pc + 4#64)).reg r := by
  simp only [call_state, CPU.reg]

theorem child_link (s : CPU) (p : Prepared s) : (child s).reg 1#5 = s.pc + 70#64 := by
  rw [child, call_projection, reg_put, if_neg (by decide), if_pos rfl, p.pc, BitVec.add_assoc]
  rfl

theorem child_reg (s : CPU) (r : Reg) (other : r ≠ 1#5) : (child s).reg r = (prepared s).reg r := by
  rw [child, call_projection]
  simp only [reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, reg_zero]
  · rfl

private theorem call_mem (t : CPU) : (call.step t).mem = t.mem := by
  simp only [call_state, Crypto.RISCV64.memory_put]

theorem child_mem (s : CPU) (p : Prepared s) :
    (child s).mem = copyWords (frameMemory s) (output s) (input s) 36 :=
  Eq.trans (call_mem (prepared s)) p.memory

end Crypto.BlsFp12Conjugate.RISCV64
