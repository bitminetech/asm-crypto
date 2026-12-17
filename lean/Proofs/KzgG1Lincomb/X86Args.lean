import Proofs.KzgBitReversal.X86Address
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


open Crypto.KzgBitReversal.X86_64 (signed_low_product)
theorem product_rsi_r15 (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .rsi (.reg .r15) none,4⟩ s
    out = {s with regs := s.regs.set .rsi (s.regs.get .rsi * s.regs.get .r15), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def times_rsi_r15 (s : Cpu) := step ⟨.imulr .q .rsi (.reg .r15) none,4⟩ s

theorem imul_rsi_r15 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rsi (.reg .r15) none,4⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .rsi * s.regs.get .r15), rip := s.rip + 4#64, flags := (times_rsi_r15 s).flags, oracle := (times_rsi_r15 s).oracle} := product_rsi_r15 s live

theorem product_rdi_r15 (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .rdi (.reg .r15) none,4⟩ s
    out = {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .r15), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def times_rdi_r15 (s : Cpu) := step ⟨.imulr .q .rdi (.reg .r15) none,4⟩ s

theorem imul_rdi_r15 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .r15) none,4⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .r15), rip := s.rip + 4#64, flags := (times_rdi_r15 s).flags, oracle := (times_rdi_r15 s).oracle} := product_rdi_r15 s live

theorem product_rdi_rsi (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .rdi (.reg .rsi) none,4⟩ s
    out = {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .rsi), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def times_rdi_rsi (s : Cpu) := step ⟨.imulr .q .rdi (.reg .rsi) none,4⟩ s

theorem imul_rdi_rsi (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .rsi) none,4⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .rsi), rip := s.rip + 4#64, flags := (times_rdi_rsi s).flags, oracle := (times_rdi_rsi s).oracle} := product_rdi_rsi s live

theorem initStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute initStart s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rsi) ∧
    t.rip = s.rip + 14#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r11 = s.rip + 961#64 ∧
    t.regs.get .r9 = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [initStart_bytes,initStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_mem_reg .q _ .rsi (by exact live) rfl,
    step_lea .q .r11 _ (by exact live) rfl,
    step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem clearStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute clearStart s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .r8) ∧
    t.rip = s.rip + 18#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 1#64 ∧
    t.regs.get .r11 = s.rip + 829#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [clearStart_bytes,clearStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_mem_reg .q _ .r8 (by exact live) rfl,
    step_mov_reg_imm .d .r15 _ (by exact live),
    step_lea .q .r11 _ (by exact live) rfl]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem clearArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute clearArgs s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 15#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r11 = s.regs.get .r11 ∧
    t.regs.get .rdi = s.regs.get .r15 * 144#64 + s.regs.get .r14 ∧
    t.regs.get .r9 = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [clearArgs_bytes,clearArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rdi _ (by exact live),
    imul_rdi_r15 _ (by exact live),
    step_add_operand _ .rdi _ _ (by exact live) (by decide),
    step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem convertArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute convertArgs s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 19#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp) + (s.regs.get .r15 <<< 5) ∧
    t.regs.get .rsi = s.regs.get .r13 + (s.regs.get .r15 <<< 5) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [convertArgs_bytes,convertArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .r9 _ (by exact live),
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_mov_reg_mem .q .rdi _ (by exact live) rfl,
    step_add_operand _ .rdi _ _ (by exact live) (by decide),
    step_lea .q .rsi _ (by exact live) rfl]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem bucketArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute bucketArgs s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rdi * 144#64 + s.regs.get .r14) ∧
    t.rip = s.rip + 27#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .rdi * 144#64 + s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .r15 * 144#64 + s.regs.get .rbp ∧
    t.regs.get .rdx = s.regs.get .r14 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [bucketArgs_bytes,bucketArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rsi _ (by exact live),
    imul_rdi_rsi _ (by exact live),
    step_add_operand _ .rdi _ _ (by exact live) (by decide),
    imul_rsi_r15 _ (by exact live),
    step_add_operand _ .rsi _ _ (by exact live) (by decide),
    step_mov_mem_reg .q _ .rdi (by exact live) rfl,
    step_mov_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem runningArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute runningArgs s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r14 + 36864#64) ∧
    t.rip = s.rip + 27#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .r14 + 36864#64 ∧
    t.regs.get .rsi = s.regs.get .r15 * 144#64 + s.regs.get .r14 ∧
    t.regs.get .rdx = s.regs.get .r14 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [runningArgs_bytes,runningArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rsi _ (by exact live),
    imul_rsi_r15 _ (by exact live),
    step_add_operand _ .rsi _ _ (by exact live) (by decide),
    step_lea .q .rdi _ (by exact live) rfl,
    step_mov_mem_reg .q _ .rdi (by exact live) rfl,
    step_mov_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem partialArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute partialArgs s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r14 + 37008#64) ∧
    t.rip = s.rip + 22#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .r14 + 37008#64 ∧
    t.regs.get .rsi = s.regs.get .r14 + 36864#64 ∧
    t.regs.get .rdx = s.regs.get .r14 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [partialArgs_bytes,partialArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ (by exact live) rfl,
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_mem_reg .q _ .rdi (by exact live) rfl,
    step_mov_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem totalArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute totalArgs s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rbx) ∧
    t.rip = s.rip + 18#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .rbx ∧
    t.regs.get .rsi = s.regs.get .r14 + 37008#64 ∧
    t.regs.get .rdx = s.regs.get .r14 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [totalArgs_bytes,totalArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi _ (by exact live),
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_mem_reg .q _ .rdi (by exact live) rfl,
    step_mov_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem twiceArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute twiceArgs s
    t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rbx) ∧
    t.rip = s.rip + 14#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .rbx ∧
    t.regs.get .rsi = s.regs.get .rbx ∧
    t.regs.get .rdx = s.regs.get .r14 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [twiceArgs_bytes,twiceArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi _ (by exact live),
    step_mov_reg_reg .q .rsi _ (by exact live),
    step_mov_mem_reg .q _ .rdi (by exact live) rfl,
    step_mov_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem bucketCopy_effect (s : Cpu) (live : s.ms = none) :
    let t := execute bucketCopy s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 8#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r9 = 0#64 ∧
    t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp + 16#64) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [bucketCopy_bytes,bucketCopyOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rdi _ (by exact live) rfl,
    step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem runningCopy_eq : runningCopy = bucketCopy := by rw [runningCopy_bytes,bucketCopy_bytes];rfl
theorem partialCopy_eq : partialCopy = bucketCopy := by rw [partialCopy_bytes,bucketCopy_bytes];rfl
theorem totalCopy_eq : totalCopy = bucketCopy := by rw [totalCopy_bytes,bucketCopy_bytes];rfl
theorem twiceCopy_eq : twiceCopy = bucketCopy := by rw [twiceCopy_bytes,bucketCopy_bytes];rfl
#print axioms bucketArgs_effect
end Crypto.Kzg.G1Lincomb.X86_64
