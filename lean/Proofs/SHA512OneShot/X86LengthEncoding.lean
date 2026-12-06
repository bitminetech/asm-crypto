import Proofs.SHA512Block.X86SeedFinalLength

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64

structure FinalLengthReadView (s out : Cpu) (count : Val) (length : Val := 21#64) : Prop where
  lo : out.regs.get .rax = Value.bswap .q (count <<< 3)
  hi : out.regs.get .rdx = Value.bswap .q (count >>> 61)
  base : out.regs.get .r12 = s.regs.get .r12
  memory : out.mem = s.mem
  pc : out.rip = s.rip + length
  live : out.ms = none

private def readCount : Instr := ⟨.mov .q (.reg .rax) (atBase .rbx 64), 4⟩
private def copyCount : Instr := ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
private def shiftHigh : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 61#8), 4⟩
private def shiftLow : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3#8), 4⟩
private def swapHigh : Instr := ⟨.bswap .q .rdx, 3⟩
private def swapLow : Instr := ⟨.bswap .q .rax, 3⟩

private def lenCountReady (s : Cpu) := run [readCount, copyCount] s

private theorem lenCount_effect (s : Cpu) (live : s.ms = none) (bytes : Val)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = bytes) :
    lenCountReady s = {s with
      regs := (s.regs.set .rax bytes).set .rdx bytes
      rip := s.rip + 7#64} := by
  let read := step readCount s
  have first : read = {s with regs := s.regs.set .rax bytes, rip := s.rip + 4#64} := by
    unfold read readCount
    rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live (by decide) (by decide)]
    simp [atBase, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Ea.addr, Ea.offset, count]
  have second : lenCountReady s = step copyCount read := rfl
  have ready : read.ms = none := by rw [first]; exact live
  rw [second]
  unfold copyCount
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ ready (by decide) (by decide), first]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, BitVec.add_assoc]

private def lenBytes (s : Cpu) := run [shiftHigh, shiftLow, swapHigh, swapLow] s

structure UnaryWordView (s out : Cpu) (dst : GPR) (word size : Val) : Prop where
  registers : out.regs = s.regs.set dst word
  memory : out.mem = s.mem
  pc : out.rip = s.rip + size
  live : out.ms = none

private theorem shiftHigh_effect (s : Cpu) (live : s.ms = none) (bytes : Val) (word : s.regs.get .rdx = bytes) :
    UnaryWordView s (step shiftHigh s) .rdx (bytes >>> 61) 4#64 := by
  constructor <;> simp (config := {decide := true}) [shiftHigh, step, Cpu.stopped, Cpu.getReg, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Flags.shiftCount, live, word]

private theorem shiftLow_effect (s : Cpu) (live : s.ms = none) (bytes : Val) (word : s.regs.get .rax = bytes) :
    UnaryWordView s (step shiftLow s) .rax (bytes <<< 3) 4#64 := by
  constructor <;> simp (config := {decide := true}) [shiftLow, step, Cpu.stopped, Cpu.getReg, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Flags.shiftCount, live, word]

private theorem swapFixed (s : Cpu) (g : GPR) (live : s.ms = none) :
    UnaryWordView s (step ⟨.bswap .q g, 3⟩ s) g (Value.bswap .q (s.regs.get g)) 3#64 := by
  constructor <;> simp [step, Cpu.stopped, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lenBytes_effect (s : Cpu) (live : s.ms = none) (bytes : Val) (high : s.regs.get .rdx = bytes)
    (low : s.regs.get .rax = bytes) : FinalLengthReadView s (lenBytes s) bytes 14#64 := by
  let a := step shiftHigh s
  let b := step shiftLow a
  let c := step swapHigh b
  let out := step swapLow c
  have first := shiftHigh_effect s live bytes high
  have aLow : a.regs.get .rax = bytes := by
    rw [show a.regs = _ from first.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax)]
    exact low
  have second := shiftLow_effect a first.live bytes aLow
  have bHigh : b.regs.get .rdx = bytes >>> 61 := by
    rw [show b.regs = _ from second.registers, show a.regs = _ from first.registers]
    simp [Regs.get_set_same, Regs.get_set_ne]
  have cHigh := swapFixed b .rdx second.live
  have cLow : c.regs.get .rax = bytes <<< 3 := by
    rw [show c.regs = _ from cHigh.registers, show b.regs = _ from second.registers]
    simp [Regs.get_set_same, Regs.get_set_ne]
  have dLow := swapFixed c .rax cHigh.live
  have shape : lenBytes s = out := rfl
  rw [shape]
  refine ⟨?_, ?_, ?_, dLow.memory.trans (cHigh.memory.trans (second.memory.trans first.memory)), ?_, dLow.live⟩
  · rw [show out.regs = _ from dLow.registers, Regs.get_set_same, cLow]
  · rw [show out.regs = _ from dLow.registers, show c.regs = _ from cHigh.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx), Regs.get_set_same, bHigh]
  · rw [show out.regs = _ from dLow.registers, show c.regs = _ from cHigh.registers,
      show b.regs = _ from second.registers, show a.regs = _ from first.registers]
    simp [Regs.get_set_ne]
  · rw [show out.rip = _ from dLow.pc, show c.rip = _ from cHigh.pc, show b.rip = _ from second.pc,
      show a.rip = _ from first.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem lengthRead_effect (s : Cpu) (live : s.ms = none) (bytes : Val)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = bytes) :
    FinalLengthReadView s (finalLengthReady s) bytes := by
  let copied := lenCountReady s
  have countState := lenCount_effect s live bytes count
  have body := lenBytes_effect copied (by rw [show copied = _ from countState]; exact live) bytes
    (by rw [show copied = _ from countState]; simp [Regs.get_set_same])
    (by rw [show copied = _ from countState]; simp [Regs.get_set_same, Regs.get_set_ne])
  have back : finalLengthReady s = lenBytes copied := rfl
  rw [back]
  refine ⟨body.lo, body.hi, ?_, ?_, ?_, body.live⟩
  · rw [body.base, show copied = _ from countState]; simp [Regs.get_set_ne]
  · rw [body.memory, show copied = _ from countState]
  · rw [body.pc, show copied = _ from countState, BitVec.add_assoc]
    rfl

theorem length_memory (s : Cpu) (live : s.ms = none) (bytes : Val)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = bytes) :
    (finalLengthDone s).mem = (s.mem.writeSize .q (s.regs.get .r12 + 112#64) (Value.bswap .q (bytes >>> 61))).writeSize .q
      (s.regs.get .r12 + 120#64) (Value.bswap .q (bytes <<< 3)) := by
  have prep := lengthRead_effect s live bytes count
  have done := finalLengthStore_effect (finalLengthReady s) prep.live
  rw [show (finalLengthDone s).mem = _ from done.memory, prep.base, prep.memory, prep.lo, prep.hi]

set_option maxRecDepth 8192 in
theorem length_keepsReg (s : Cpu) (live : s.ms = none) (bytes : Val)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = bytes)
    (r : GPR) (notLo : r ≠ .rax) (notHi : r ≠ .rdx) :
    (finalLengthDone s).regs.get r = s.regs.get r := by
  let copied := lenCountReady s
  let a := step shiftHigh copied
  let b := step shiftLow a
  let c := step swapHigh b
  let d := step swapLow c
  have copy := lenCount_effect s live bytes count
  have first := shiftHigh_effect copied (by rw [show copied = _ from copy]; exact live) bytes
    (by rw [show copied = _ from copy, Regs.get_set_same])
  have aLow : a.regs.get .rax = bytes := by
    rw [show a.regs = _ from first.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax),
      show copied = _ from copy, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax), Regs.get_set_same]
  have second := shiftLow_effect a first.live bytes aLow
  have third := swapFixed b .rdx second.live
  have fourth := swapFixed c .rax third.live
  have write := finalLengthStore_effect d fourth.live
  rw [show (finalLengthDone s).regs = d.regs from write.regs,
    show d.regs = _ from fourth.registers, show c.regs = _ from third.registers,
    show b.regs = _ from second.registers, show a.regs = _ from first.registers,
    show copied = _ from copy]
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm notLo), Regs.get_set_ne _ _ _ _ (Ne.symm notHi)]

end Crypto.SHA512OneShot.X86_64
