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
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r15 = s.regs.get .r15 := by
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


open Crypto.Kzg.FrMul (pack wordRadix)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem product_body_value (s : Cpu) (live : s.ms = none) (top : s.regs.get .r15 = 0#64)
    (cf : s.flags.cf = false) (oflag : s.flags.of = false) :
    pack (allValues (execute productBody s)) = pack (values s) +
      (s.regs.get .rdx).toNat * pack (operands s) := by
  let mid := execute columns s
  let out := execute finishCarries mid
  have col := columns_effect s live
  have sw := sweep_value (s.regs.get .rdx) (operands s) (values s) s.flags.cf s.flags.of (by simp [values, operands])
  have bridge : pack (values mid) + wordRadix ^ 6 * mid.flags.cf.toNat +
      wordRadix ^ 7 * mid.flags.of.toNat = pack (values s) + (s.regs.get .rdx).toNat * pack (operands s) := by
    dsimp only at sw
    rw [← col.1, ← col.2.1, ← col.2.2.1] at sw
    simpa [operands, cf, oflag] using sw
  have frame := flush_effect mid col.2.2.2.2.1
  have high := flush_value (mid.regs.get .r14) mid.flags.cf mid.flags.of
  have zero : mid.regs.get .r15 = 0#64 := col.2.2.2.2.2.2.2.2.2.trans top
  have keep := frame.2.2.2.2.2.2
  have shape : productBody = columns ++ finishCarries := by decide +kernel
  rw [shape, Crypto.BlsFpMul.X86_64.execute_append]
  change pack (allValues out) = _
  simp only [allValues, values, List.cons_append, List.nil_append, pack]
  rw [keep .r8 (by decide) (by decide) (by decide), keep .r9 (by decide) (by decide) (by decide),
      keep .r10 (by decide) (by decide) (by decide), keep .r11 (by decide) (by decide) (by decide),
      keep .r12 (by decide) (by decide) (by decide), keep .r13 (by decide) (by decide) (by decide),
      frame.1, frame.2.1, zero]
  simp only [values, pack] at bridge
  norm_num [wordRadix, zero] at bridge high ⊢
  nlinarith


theorem product_body_frame (s : Cpu) (live : s.ms = none) :
    let out := execute productBody s
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  let mid := execute columns s
  have col := columns_effect s live
  have frame := flush_effect mid col.2.2.2.2.1
  have shape : productBody = columns ++ finishCarries := by decide +kernel
  rw [shape, Crypto.BlsFpMul.X86_64.execute_append]
  change (execute finishCarries mid).mem = s.mem ∧ _
  exact ⟨frame.2.2.2.2.1.trans col.2.2.2.1, frame.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rdx (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rsi (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rbx (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rsp (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.2.2.1⟩


end Crypto.BlsFpMul.X86_64.ADX
