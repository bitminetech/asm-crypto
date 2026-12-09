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

end Crypto.BlsFpMul.X86_64.ADX
