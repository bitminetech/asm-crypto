import Proofs.SHA512Block.X86SeedFinalImages
import Proofs.SHA512Block.X86FirstRound

namespace Crypto.SHA512Block.X86_64

open X86

def finalLengthRead := finalLengthCode.take 6
def finalLengthStore := finalLengthCode.drop 6
def finalLengthReady (s : Cpu) := run finalLengthRead s
def finalLengthDone (s : Cpu) := run finalLengthStore (finalLengthReady s)

structure FinalLengthReadView (s out : Cpu) (length : Val := 21#64) : Prop where
  lo : out.regs.get .rax = 0x0001000000000000#64
  hi : out.regs.get .rdx = 0#64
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

private theorem lenCount_effect (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64) :
    lenCountReady s = {s with
      regs := (s.regs.set .rax 32#64).set .rdx 32#64
      rip := s.rip + 7#64} := by
  let read := step readCount s
  have first : read = {s with regs := s.regs.set .rax 32#64, rip := s.rip + 4#64} := by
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

private theorem shiftHigh_effect (s : Cpu) (live : s.ms = none) (word : s.regs.get .rdx = 32#64) :
    UnaryWordView s (step shiftHigh s) .rdx 0#64 4#64 := by
  constructor <;> simp (config := {decide := true}) [shiftHigh, step, Cpu.stopped, Cpu.getReg, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, live, word]
  congr 1

private theorem shiftLow_effect (s : Cpu) (live : s.ms = none) (word : s.regs.get .rax = 32#64) :
    UnaryWordView s (step shiftLow s) .rax 256#64 4#64 := by
  constructor <;> simp (config := {decide := true}) [shiftLow, step, Cpu.stopped, Cpu.getReg, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, live, word]
  congr 1

private theorem swapFixed (s : Cpu) (g : GPR) (live : s.ms = none) :
    UnaryWordView s (step ⟨.bswap .q g, 3⟩ s) g (Value.bswap .q (s.regs.get g)) 3#64 := by
  constructor <;> simp [step, Cpu.stopped, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lenBytes_effect (s : Cpu) (live : s.ms = none) (high : s.regs.get .rdx = 32#64)
    (low : s.regs.get .rax = 32#64) : FinalLengthReadView s (lenBytes s) 14#64 := by
  let a := step shiftHigh s
  let b := step shiftLow a
  let c := step swapHigh b
  let out := step swapLow c
  have first := shiftHigh_effect s live high
  have aLow : a.regs.get .rax = 32#64 := by
    rw [show a.regs = _ from first.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax)]
    exact low
  have second := shiftLow_effect a first.live aLow
  have bHigh : b.regs.get .rdx = 0#64 := by
    rw [show b.regs = _ from second.registers, show a.regs = _ from first.registers]
    simp [Regs.get_set_same, Regs.get_set_ne]
  have cHigh := swapFixed b .rdx second.live
  have cLow : c.regs.get .rax = 256#64 := by
    rw [show c.regs = _ from cHigh.registers, show b.regs = _ from second.registers]
    simp [Regs.get_set_same, Regs.get_set_ne]
  have dLow := swapFixed c .rax cHigh.live
  have shape : lenBytes s = out := rfl
  rw [shape]
  refine ⟨?_, ?_, ?_, dLow.memory.trans (cHigh.memory.trans (second.memory.trans first.memory)), ?_, dLow.live⟩
  · rw [show out.regs = _ from dLow.registers, Regs.get_set_same, cLow]
    decide +kernel
  · rw [show out.regs = _ from dLow.registers, show c.regs = _ from cHigh.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx), Regs.get_set_same, bHigh]
    decide +kernel
  · rw [show out.regs = _ from dLow.registers, show c.regs = _ from cHigh.registers,
      show b.regs = _ from second.registers, show a.regs = _ from first.registers]
    simp [Regs.get_set_ne]
  · rw [show out.rip = _ from dLow.pc, show c.rip = _ from cHigh.pc, show b.rip = _ from second.pc,
      show a.rip = _ from first.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem finalLengthRead_effect (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64) :
    FinalLengthReadView s (finalLengthReady s) := by
  let copied := lenCountReady s
  have countState := lenCount_effect s live count
  have body := lenBytes_effect copied (by rw [show copied = _ from countState]; exact live)
    (by rw [show copied = _ from countState]; simp [Regs.get_set_same])
    (by rw [show copied = _ from countState]; simp [Regs.get_set_same, Regs.get_set_ne])
  have back : finalLengthReady s = lenBytes copied := rfl
  rw [back]
  refine ⟨body.lo, body.hi, ?_, ?_, ?_, body.live⟩
  · rw [body.base, show copied = _ from countState]; simp [Regs.get_set_ne]
  · rw [body.memory, show copied = _ from countState]
  · rw [body.pc, show copied = _ from countState, BitVec.add_assoc]
    rfl

structure FinalLengthStoreView (s out : Cpu) : Prop where
  memory : out.mem = (s.mem.writeSize .q (s.regs.get .r12 + 112#64) (s.regs.get .rdx)).writeSize .q
    (s.regs.get .r12 + 120#64) (s.regs.get .rax)
  regs : out.regs = s.regs
  pc : out.rip = s.rip + 10#64
  live : out.ms = none

private theorem storeLength (s : Cpu) (src : GPR) (off : Val) (live : s.ms = none) :
    step ⟨.mov .q (atBase .r12 off) (.reg src), 5⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get .r12 + off) (s.regs.get src)
      rip := s.rip + 5#64} := by
  simp [atBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

theorem finalLengthStore_effect (s : Cpu) (live : s.ms = none) :
    FinalLengthStoreView s (run finalLengthStore s) := by
  let a := step ⟨.mov .q (atBase .r12 112) (.reg .rdx), 5⟩ s
  have first := storeLength s .rdx 112 live
  have seq : run finalLengthStore s = step ⟨.mov .q (atBase .r12 120) (.reg .rax), 5⟩ a := rfl
  have next := storeLength a .rax 120 (by rw [show a = _ from first]; exact live)
  rw [seq, next, show a = _ from first]
  exact ⟨rfl, rfl, by rw [BitVec.add_assoc]; rfl, live⟩

theorem finalLength_memory (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64) :
    (finalLengthDone s).mem = (s.mem.writeSize .q (s.regs.get .r12 + 112#64) 0#64).writeSize .q
      (s.regs.get .r12 + 120#64) 0x0001000000000000#64 := by
  have prep := finalLengthRead_effect s live count
  have done := finalLengthStore_effect (finalLengthReady s) prep.live
  rw [show (finalLengthDone s).mem = _ from done.memory, prep.base, prep.memory, prep.lo, prep.hi]

set_option maxRecDepth 8192 in
theorem finalLength_keepsReg (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64)
    (r : GPR) (notLo : r ≠ .rax) (notHi : r ≠ .rdx) :
    (finalLengthDone s).regs.get r = s.regs.get r := by
  let copied := lenCountReady s
  let a := step shiftHigh copied
  let b := step shiftLow a
  let c := step swapHigh b
  let d := step swapLow c
  have copy := lenCount_effect s live count
  have first := shiftHigh_effect copied (by rw [show copied = _ from copy]; exact live)
    (by rw [show copied = _ from copy, Regs.get_set_same])
  have aLow : a.regs.get .rax = 32#64 := by
    rw [show a.regs = _ from first.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax),
      show copied = _ from copy, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax), Regs.get_set_same]
  have second := shiftLow_effect a first.live aLow
  have third := swapFixed b .rdx second.live
  have fourth := swapFixed c .rax third.live
  have write := finalLengthStore_effect d fourth.live
  rw [show (finalLengthDone s).regs = d.regs from write.regs,
    show d.regs = _ from fourth.registers, show c.regs = _ from third.registers,
    show b.regs = _ from second.registers, show a.regs = _ from first.registers,
    show copied = _ from copy]
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm notLo), Regs.get_set_ne _ _ _ _ (Ne.symm notHi)]

end Crypto.SHA512Block.X86_64
