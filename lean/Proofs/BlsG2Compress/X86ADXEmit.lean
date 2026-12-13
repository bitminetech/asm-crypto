import Proofs.BlsG2Compress.X86ADXFragments
import Proofs.BlsG2Compress.Encoding
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

private def shiftSign : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 5), 3⟩
private def mergeMask : Instr := ⟨.bin .or .d (.reg .rax) (.reg .r12), 3⟩
private def storeFlags : Instr := ⟨.bin .or .b (.mem (fromReg .rbp)) (.reg .rax), 3⟩

def resultByte (s : Cpu) : Val :=
  Value.trunc .b (s.mem.readSize .b (s.regs.get .rbp) |||
    ((s.mem.readSize .q (s.regs.get .rsp + 192#64) <<< 5) ||| s.regs.get .r12))

structure Emitted (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .b (s.regs.get .rbp) (resultByte s)
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 17#64
  live : t.ms = none

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    (step storeFlags s).mem = s.mem.writeSize .b (s.regs.get .rbp)
      (Value.trunc .b (s.mem.readSize .b (s.regs.get .rbp) ||| Value.trunc .b (s.regs.get .rax))) ∧
    (step storeFlags s).regs = s.regs ∧ (step storeFlags s).rip = s.rip + 3#64 ∧ (step storeFlags s).ms = none := by
  constructor
  · simp (config := {decide := true}) [storeFlags, step, Cpu.stopped, live, Cpu.undefBit, Oracle.draw,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.readMem,
      fromReg, Ea.addr, Ea.offset, Cpu.writeMem]
  · simp (config := {decide := true}) [storeFlags, step, Cpu.stopped, live, Cpu.undefBit, Oracle.draw,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem emit_effect (s : Cpu) (live : s.ms = none) : Emitted s (execute emit s) := by
  let loaded := step (loadWord .rax .rsp 192 8) s
  have load := load_word_effect s .rax .rsp 192 8 live
  have loadedLive : loaded.ms = none := (congrArg Cpu.ms load).trans live
  let shifted := step shiftSign loaded
  have shiftRegisters : shifted.regs = loaded.regs.set .rax
      (Value.writeView .d (loaded.regs.get .rax) (Value.trunc .d (Value.trunc .d (loaded.regs.get .rax) <<< 5))) := by
    simp (config := {decide := true}) [shifted, shiftSign, step, Cpu.stopped, loadedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_same, Flags.shiftCount]
  have shiftMemory : shifted.mem = loaded.mem := by
    simp (config := {decide := true}) [shifted, shiftSign, step, Cpu.stopped, loadedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags]
  have shiftPC : shifted.rip = loaded.rip + 3#64 := by
    simp (config := {decide := true}) [shifted, shiftSign, step, Cpu.stopped, loadedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags]
  have shiftedLive : shifted.ms = none := by
    simp (config := {decide := true}) [shifted, shiftSign, step, Cpu.stopped, loadedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags]
  let merged := step mergeMask shifted
  have merge := step_or_reg_reg (s := shifted) (len := 3) .d .rax .r12 shiftedLive
  have mergedLive : merged.ms = none := (congrArg Cpu.ms merge).trans shiftedLive
  have mergedRegs := congrArg Cpu.regs merge
  have mergedMem := congrArg Cpu.mem merge
  have mergedPC := congrArg Cpu.rip merge
  have result := store_effect merged mergedLive
  have loadMem := congrArg Cpu.mem load
  have loadMemory : loaded.mem = s.mem := loadMem
  have memory : merged.mem = s.mem := mergedMem.trans (shiftMemory.trans loadMemory)
  have atStack : merged.regs.get .rsp = s.regs.get .rsp := by
    change merged.regs = _ at mergedRegs
    rw [mergedRegs, shiftRegisters, show loaded.regs = _ from congrArg Cpu.regs load]
    simp [Regs.get_set_ne]
  have atInput : merged.regs.get .rbx = s.regs.get .rbx := by
    change merged.regs = _ at mergedRegs
    rw [mergedRegs, shiftRegisters, show loaded.regs = _ from congrArg Cpu.regs load]
    simp [Regs.get_set_ne]
  have atOutput : merged.regs.get .rbp = s.regs.get .rbp := by
    change merged.regs = _ at mergedRegs
    rw [mergedRegs, shiftRegisters, show loaded.regs = _ from congrArg Cpu.regs load]
    simp [Regs.get_set_ne]
  have atPC : merged.rip = s.rip + 14#64 := by
    change merged.rip = _ at mergedPC
    rw [mergedPC, shiftPC, show loaded.rip = _ from congrArg Cpu.rip load]
    simp [BitVec.add_assoc]
  change Emitted s (step storeFlags merged)
  refine ⟨?_, ?_, ?_, ?_, ?_, result.2.2.2⟩
  · rw [result.1, memory, atOutput, resultByte]
    apply congrArg (s.mem.writeSize .b (s.regs.get .rbp))
    change merged.regs = _ at mergedRegs
    rw [mergedRegs, Regs.get_set_same]
    simp (config := {decide := true}) only [Cpu.getReg, shiftRegisters,
      show loaded.regs = _ from congrArg Cpu.regs load, Regs.get_set_same, Regs.get_set_ne, Ne, GPR.noConfusion,
      Value.writeView, Value.trunc, Size.mask]
    bv_kernel
  · rw [result.2.1, atStack]
  · rw [result.2.1, atInput]
  · rw [result.2.1, atOutput]
  · rw [result.2.2.1, atPC]
    simp [BitVec.add_assoc]

end Crypto.BlsG2Compress.X86_64.ADX
