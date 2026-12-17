import Proofs.ModularAdd.X86Subtract
import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.X86Operations

namespace Crypto.Kzg.G1Lincomb.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.ChaCha20.X86_64 (fromReg)


private theorem extend_zero (x : BitVec 8) : x.setWidth 64 = 0#64 ↔ x = 0#8 := by
  revert x; decide +kernel

theorem scanDigit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 39#64) = true) :
    let t := execute scanDigit s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8)) ≠ 0#8 then 39#64 else 20#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r10 = (s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8))).zeroExtend 64 ∧
    t.regs.get .r8 = s.regs.get .r8 := by
  have trunc (x : BitVec 8) : (x.setWidth 64 &&& 255#64 &&& 4294967295#64) = x.setWidth 64 := by revert x; decide +kernel
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scanDigit_bytes,scanDigitOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .r9 _ (by exact live),
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_add_operand _ .r9 _ _ (by exact live) (by decide),
    step_movx_memsrc .zero .d .b .r10 _ (by exact live) rfl,
    step_test_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,trunc,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Mem.readSize,Mem.readN,Value.zext,Value.uval,BitVec.lt_def,extend_zero,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

theorem bucketDigit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 86#64) = true) :
    let t := execute bucketDigit s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64))) = 0#8 then 86#64 else 25#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = (s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)))).zeroExtend 64 := by
  have trunc (x : BitVec 8) : (x.setWidth 64 &&& 255#64 &&& 4294967295#64) = x.setWidth 64 := by revert x; decide +kernel
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [bucketDigit_bytes,bucketDigitOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .r9 _ (by exact live),
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_add_operand _ .r9 _ _ (by exact live) (by decide),
    step_mov_reg_mem .q .r8 _ (by exact live) rfl,
    step_movx_memsrc .zero .d .b .rdi _ (by exact live) rfl,
    step_test_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,trunc,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Mem.readSize,Mem.readN,Value.zext,Value.uval,BitVec.lt_def,extend_zero,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

#print axioms bucketDigit_effect
end Crypto.Kzg.G1Lincomb.X86_64
