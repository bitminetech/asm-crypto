import Proofs.AES128GHASH.X86.MultiplyReplay
import Proofs.AES128GHASH.X86.Encoding
import Proofs.Poly1305.X86MacFragments

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move move_effect)

private def xorReg (sz : Size) (dst src : GPR) : Instr := ⟨.bin .xor sz (.reg dst) (.reg src), 3⟩
private def swap (r : GPR) : Instr := ⟨.bswap .q r, 3⟩

def absorb (dst : GPR) (off : Val) (width : Nat) : List Instr :=
  [loadWord .rax .rdx off width, swap .rax, xorReg .q dst .rax]

def advanceBlock : List Instr :=
  [⟨.bin .add .q (.reg .rdx) (.imm 16), 4⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 16), 4⟩]

def prepareRounds : List Instr :=
  [xorReg .d .r12 .r12, xorReg .d .r13 .r13, move .r14 .r10, move .r15 .r11,
    ⟨.mov .d (.reg .rbx) (.imm 128), 5⟩]

def prepareBlock : List Instr := absorb .r8 0 3 ++ absorb .r9 8 4 ++ advanceBlock ++ prepareRounds

theorem prepare_bytes :
    ((x86_64.filter fun (off, _) => 0x5b ≤ off && off < 0x87).map Prod.snd).mapM x86DecodeGhash =
      some prepareBlock := by decide +kernel

private theorem swapped (s : Cpu) (r : GPR) (live : s.ms = none) :
    X86.step (swap r) s = {s with regs := s.regs.set r (Value.bswap .q (s.regs.get r)), rip := s.rip + 3#64} := by
  simp [swap, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg]

set_option maxRecDepth 8192 in
theorem absorb_effect (s : Cpu) (dst : GPR) (off : Val) (width : Nat) (live : s.ms = none)
    (notAccumulator : dst ≠ .rax) :
    let out := execute (absorb dst off width) s
    out.regs.get dst = s.regs.get dst ^^^ Value.bswap .q (s.mem.readSize .q (s.regs.get .rdx + off)) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧ out.rip = s.rip + BitVec.ofNat 64 (width + 6) ∧
    ∀ r, r ≠ dst → r ≠ .rax → out.regs.get r = s.regs.get r := by
  simp only [absorb, execute, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, swapped _ _ (by exact live), xorReg, step_xor_reg_reg _ _ _ (by exact live)]
  simp only [Cpu.getReg, Value.trunc_q, Value.writeView, Bool.false_eq_true, if_false]
  refine ⟨?_, by trivial, live, ?_, ?_, ?_⟩
  · rw [Regs.get_set_same, Regs.get_set_same, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ notAccumulator.symm, Regs.get_set_ne _ _ _ _ notAccumulator.symm]
  · rfl
  · rw [BitVec.ofNat_add, BitVec.add_assoc]
    have folded : BitVec.ofNat 64 6 = 3#64 + 3#64 := rfl
    rw [folded]
    simp only [BitVec.add_assoc]
  · intro r different notRax
    rw [Regs.get_set_ne _ _ _ _ different.symm, Regs.get_set_ne _ _ _ _ notRax.symm,
      Regs.get_set_ne _ _ _ _ notRax.symm]

private theorem advance_pointer (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.reg .rdx) (.imm 16), 4⟩ s =
      { s with
        regs := s.regs.set .rdx (s.regs.get .rdx + 16#64)
        flags := Flags.add .q (s.regs.get .rdx) (16#64) s.flags
        rip := s.rip + 4#64 } := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.getReg, Value.writeView,
    Flags.addResult, Value.trunc_q]

set_option maxRecDepth 8192 in
theorem advance_block_effect (s : Cpu) (live : s.ms = none) :
    let out := execute advanceBlock s
    out.regs.get .rdx = s.regs.get .rdx + 16#64 ∧ out.regs.get .rcx = s.regs.get .rcx - 16#64 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧ out.rip = s.rip + 8#64 ∧
    ∀ r, r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r := by
  simp only [advanceBlock, execute, List.foldl_cons, List.foldl_nil]
  rw [advance_pointer s live, step_sub_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) only [Cpu.getReg, Cpu.readOperand, Value.trunc_q, Value.writeView,
    Flags.addResult, Flags.subResult, Regs.get_set_same, Regs.get_set_ne, Flags.add, Flags.sub, Flags.fromResult,
    BitVec.add_assoc, BitVec.reduceAdd, true_and, and_true, eq_self, if_false, live]
  refine ⟨rfl, ?_⟩
  intro r notDX notCX
  rw [Regs.get_set_ne _ _ _ _ notCX.symm, Regs.get_set_ne _ _ _ _ notDX.symm]

set_option maxRecDepth 8192 in
theorem initialize_effect (s : Cpu) (live : s.ms = none) :
    let out := execute prepareRounds s
    values out.regs = ⟨(values s.regs).input, ⟨0, 0⟩, ⟨s.regs.get .r10, s.regs.get .r11⟩⟩ ∧
    out.regs.get .rbx = 128#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
    out.rip = s.rip + 17#64 := by
  simp only [prepareRounds, xorReg, execute, List.foldl_cons, List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live, step_xor_reg_reg _ _ _ (by exact live),
    move_effect _ .r14 .r10 (by exact live), move_effect _ .r15 .r11 (by exact live),
    step_mov_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) only [values, Cpu.getReg, Value.trunc_q, Value.writeView,
    Flags.logic, Flags.fromResult, Regs.get_set_same, Regs.get_set_ne, BitVec.xor_self,
    Value.trunc, Size.mask, BitVec.and_zero, BitVec.reduceAnd, BitVec.add_assoc, BitVec.reduceAdd,
    eq_self, and_true, true_and, live] <;> rfl

def commitBlock : List Instr :=
  [move .r8 .r12, move .r9 .r13, ⟨.jmp (.rel (-173#64)), 5⟩]

theorem commit_bytes :
    ((x86_64.filter fun (off, _) => 0xcd ≤ off && off < 0xd8).map Prod.snd).mapM x86DecodeGhash =
      some commitBlock := by decide +kernel

#print axioms absorb_effect
#print axioms advance_block_effect
#print axioms initialize_effect
end AES128GHASH.X86_64
