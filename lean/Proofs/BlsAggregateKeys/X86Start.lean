import Proofs.Poly1305.X86AeadEffects
import Proofs.BlsG1Add.X86StandardFillMemory
import Proofs.BlsAggregateKeys.X86Setup

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)


open Crypto.Poly1305.X86_64 (addReg add_reg_effect lea_word_effect)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

theorem first_effect (s : Cpu) (live : s.ms = none) :
    let t := step firstKey s
    t.regs.get .r12 = s.regs.get .r12 + s.regs.get .rbx ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.rip = s.rip + 3#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  rw [show firstKey = addReg .r12 .rbx from rfl,add_reg_effect _ _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live]

theorem first_start (s : Cpu) (live : s.ms = none) :
    let t := execute startX s
    t.regs.get .rcx = s.rip + 37309#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 0#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 11#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 := by
  simp (config := {decide := true}) [startX, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal] <;> bv_omega

theorem second_start (s : Cpu) (live : s.ms = none) :
    let t := execute startY s
    t.regs.get .rcx = s.rip + 37252#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 48#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 12#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 := by
  simp (config := {decide := true}) [startY, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal] <;> bv_omega

theorem clear_start (s : Cpu) (live : s.ms = none) :
    let t := execute startZ s
    t.regs.get .rcx = s.regs.get .rsp+96#64 ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+7#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 := by
  simp (config := {decide := true}) [startZ,execute,lea_word_effect,clearEax,clear_register,
    Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc]

end Crypto.BlsAggregateKeys.X86_64
