import Proofs.BlsFpMul.X86ADXArithmetic
import Proofs.BlsFpMul.X86Product

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.Poly1305 (Word addWord mulWords)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrMul.X86_64 (inputWord)

def values (s : Cpu) : List Word :=
  [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11,
   s.regs.get .r12, s.regs.get .r13, s.regs.get .r14]

def operands (s : Cpu) : List Word :=
  [inputWord s .rsi 0, inputWord s .rsi 8, inputWord s .rsi 16,
   inputWord s .rsi 24, inputWord s .rsi 32, inputWord s .rsi 40]

def columns : List Instr := productBody.take 18

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
theorem columns_effect (s : Cpu) (live : s.ms = none) :
    let out := execute columns s
    let expected := sweep (s.regs.get .rdx) (operands s) (values s) s.flags.cf s.flags.of
    values out = expected.1 ∧ out.flags.cf = expected.2.1 ∧ out.flags.of = expected.2.2 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [columns, productBody, column, mulSource, execute,
    mulx_memory, adcx_register, adox_register, live, fromReg, Ea.lock, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, unsigned_product, Crypto.Poly1305.X86_64.adc_word, carry_value,
    values, operands, inputWord, sweep]

def allValues (s : Cpu) : List Word := values s ++ [s.regs.get .r15]

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s =
      { s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64 } := by
  rw [step_mov_reg_imm _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem flush_effect (s : Cpu) (live : s.ms = none) :
    let a := addWord (s.regs.get .r14) 0#64 s.flags.cf
    let b := addWord (s.regs.get .r15) 0#64 s.flags.of
    let c := addWord b.1 0#64 a.2
    let out := execute finishCarries s
    out.regs.get .r14 = a.1 ∧ out.regs.get .r15 = c.1 ∧
      out.flags.cf = c.2 ∧ out.flags.of = b.2 ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r, r ≠ .rax → r ≠ .r14 → r ≠ .r15 → out.regs.get r = s.regs.get r := by
  simp only [finishCarries, execute, List.foldl_cons, List.foldl_nil, zero_rax s live]
  simp (config := {decide := true}) [adcx_register, adox_register, live, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Cpu.readOperand,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne,
    Crypto.Poly1305.X86_64.adc_word, carry_value]
  intro r a b c
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c]


end Crypto.BlsFpMul.X86_64.ADX
