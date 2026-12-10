import Proofs.Ed25519ScalarAdd.X86Code
import Proofs.ModularAdd.X86Subtract

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand adc_carry add_carry)
open Crypto.X86_64 (byteView byteView_read64)

def readLimbs (mem : Mem) (base : Word) : Words :=
  let m := byteView mem
  ⟨m.read64 base, m.read64 (base + 8#64), m.read64 (base + 16#64), m.read64 (base + 24#64)⟩

def limbsInRegisters (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

def coreClobbered : List GPR := [.rax, .r8, .r9, .r10, .r11]

private theorem carry_value (carry : Bool) :
    (addWord 0#64 0#64 carry).1 = BitVec.ofNat 64 carry.toNat := by
  cases carry <;> decide

private theorem step_move_eax_zero (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s =
      (s.setReg .q .rax 0#64).setRip (s.rip + 5#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem add_effect (s : Cpu) (live : s.ms = none) :
    let result := addLimbs (readLimbs s.mem (s.regs.get .rdi)) (readLimbs s.mem (s.regs.get .rsi))
    let out := execute loadsAdd s
    limbsInRegisters out = result.1 ∧ out.regs.get .rax = BitVec.ofNat 64 result.2.toNat ∧
      out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [
    loadsAdd, execute, step_mov, step_add_operand, step_adc_operand, step_move_eax_zero, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem, atReg, fromReg, Ea.addr, Ea.offset,
    Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same, byteView_read64,
    readLimbs, limbsInRegisters, addLimbs, adc_carry, add_carry, carry_value]
  intro r preserved
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, n8, n9, n10, n11⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

end Crypto.Ed25519.ScalarAdd.X86_64
