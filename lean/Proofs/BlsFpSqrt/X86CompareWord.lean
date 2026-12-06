import Proofs.BlsFpSqrt.X86Code
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpSqrt.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect leaWord lea_word_effect)

def xorRight : Instr := ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)), 3⟩
def accumulateWord : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩

def compareWord : List Instr :=
  [loadWord .r8 .rcx 0 3, xorRight, accumulateWord, leaWord .rcx .rcx 8 4, leaWord .rdx .rdx 8 4]

def compareSetup : List Instr :=
  [leaWord .rcx .rsp 48 5, leaWord .rdx .rbp 0 4, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def compareTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

theorem compare_shape : (compare.mapM decodeChunk) =
    some (compareSetup ++ (List.replicate 6 compareWord).flatten ++ [compareTest]) := by
  decide +kernel

private theorem xor_step (s : Cpu) (live : s.ms = none) :
    step xorRight s =
      let value := s.regs.get .r8 ^^^ s.mem.readSize .q (s.regs.get .rdx)
      ((s.undefBit.2.setFlags (Flags.logic .q value s.undefBit.1 s.flags)).setReg .q .r8 value).setRip
        (s.rip + 3#64) := by
  simp [xorRight, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, fromReg, Ea.addr, Ea.offset]

structure ComparedWord (s t : Cpu) : Prop where
  live : t.ms = s.ms
  pc : t.rip = s.rip + 17#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  source : t.regs.get .rbp = s.regs.get .rbp
  left : t.regs.get .rcx = s.regs.get .rcx + 8#64
  right : t.regs.get .rdx = s.regs.get .rdx + 8#64
  difference : t.regs.get .rax = s.regs.get .rax |||
    (s.mem.readSize .q (s.regs.get .rcx) ^^^ s.mem.readSize .q (s.regs.get .rdx))

set_option maxHeartbeats 3000000 in
theorem compare_word (s : Cpu) (live : s.ms = none) : ComparedWord s (execute compareWord s) := by
  simp only [compareWord, execute, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, xor_step _ (by exact live)]
  constructor <;>
    simp (config := {decide := true}) [accumulateWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne,
      leaWord, fromReg, Ea.offset, BitVec.add_assoc]

end Crypto.BlsFpSqrt.X86_64
