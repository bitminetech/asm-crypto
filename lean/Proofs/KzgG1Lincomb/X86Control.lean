import Proofs.ModularAdd.RISCVEffects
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

theorem initGuard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 527#64) = true) :
    let t := execute initGuard s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r12 = 0#64 then 527#64 else 9#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [initGuard_bytes,initGuardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem convertStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute convertStart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 3#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [convertStart_bytes,convertStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem convertNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-24#64)) = true) :
    let t := execute convertNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-24#64) else 9#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + 1#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [convertNext_bytes,convertNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ .r15 _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem scanStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute scanStart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 6#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r8 = 32#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scanStart_bytes,scanStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .r8 _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

private theorem scanWindow_first (s : Cpu) (live : s.ms = none) :
    let t := execute [⟨.bin .sub .q (.reg .r8) (.imm 1#64), 4⟩] s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 4#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r8 = s.regs.get .r8 - 1#64 := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [Crypto.P256.ModAdd.X86_64.step_sub_operand _ _ _ _ live (by decide)]
  simp (config := {decide := true}) [Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cpu.readOperand,Cpu.getReg,
    Regs.get_set_same,Regs.get_set_ne,Value.writeView_q,Value.trunc_q,Value.writeView,Value.trunc,Size.mask,
    ← Crypto.P256.ModAdd.RISCV64.sub_lo,BitVec.add_assoc,live]

private theorem scanWindow_last (s : Cpu) (live : s.ms = none) :
    let t := execute [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩] s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 3#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 0#64 ∧
    t.regs.get .r8 = s.regs.get .r8 := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cpu.readOperand,Cpu.getReg,
    Regs.get_set_same,Regs.get_set_ne,Value.writeView_q,Value.trunc_q,Value.writeView,Value.trunc,Size.mask,
    ← Crypto.P256.ModAdd.RISCV64.sub_lo,BitVec.add_assoc,live]

theorem scanWindow_effect (s : Cpu) (live : s.ms = none) :
    let t := execute scanWindow s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 7#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 0#64 ∧
    t.regs.get .r8 = s.regs.get .r8 - 1#64 := by
  rw [scanWindow_bytes,scanWindowOps]
  let u := execute [⟨.bin .sub .q (.reg .r8) (.imm 1#64), 4⟩] s
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10⟩ := scanWindow_first s live
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := scanWindow_last u u0
  change let t := execute [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩] u
         t.ms = none ∧
         t.mem = s.mem ∧
         t.rip = s.rip + 7#64 ∧
         t.regs.get .rsp = s.regs.get .rsp ∧
         t.regs.get .rbx = s.regs.get .rbx ∧
         t.regs.get .rbp = s.regs.get .rbp ∧
         t.regs.get .r12 = s.regs.get .r12 ∧
         t.regs.get .r13 = s.regs.get .r13 ∧
         t.regs.get .r14 = s.regs.get .r14 ∧
         t.regs.get .r15 = 0#64 ∧
         t.regs.get .r8 = s.regs.get .r8 - 1#64
  dsimp only
  refine ⟨v0,v1.trans u1,?_,v3.trans u3,v4.trans u4,v5.trans u5,v6.trans u6,v7.trans u7,v8.trans u8,v9,v10.trans u10⟩
  rw [v2,show u.rip = _ from u2,BitVec.add_assoc]
  <;> rfl

theorem scanNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-20#64)) = true) :
    let t := execute scanNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-20#64) else 9#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + 1#64 ∧
    t.regs.get .r8 = s.regs.get .r8 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scanNext_bytes,scanNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ .r15 _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem scanMore_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-36#64)) = true) :
    let t := execute scanMore s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r8 ≠ 0#64 then (-36#64) else 5#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r8 = s.regs.get .r8 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scanMore_bytes,scanMoreOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem scanEnd_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 435#64) = true) :
    let t := execute scanEnd s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 435#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scanEnd_bytes,scanEndOps,execute,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem clearNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-36#64)) = true) :
    let t := execute clearNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + 1#64 < 258#64 then (-36#64) else 13#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + 1#64 ∧
    t.regs.get .r11 = s.regs.get .r11 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [clearNext_bytes,clearNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ .r15 _ _ (by exact live) (by decide)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem bucketStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute bucketStart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 3#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [bucketStart_bytes,bucketStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem bucketNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-86#64)) = true) :
    let t := execute bucketNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-86#64) else 9#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + 1#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [bucketNext_bytes,bucketNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ .r15 _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem runningStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute runningStart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 6#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 255#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [runningStart_bytes,runningStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .r15 _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem runningNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-117#64)) = true) :
    let t := execute runningNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + (-1#64) ≠ 0#64 then (-117#64) else 6#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + (-1#64) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [runningNext_bytes,runningNextOps,execute,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem totalGuard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 84#64) = true) :
    let t := execute totalGuard s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.mem.readSize .q (s.regs.get .rsp + 8#64) = 0#64 then 84#64 else 10#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [totalGuard_bytes,totalGuardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 _ (by exact live) rfl,
    step_test_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem twiceStart_effect (s : Cpu) (live : s.ms = none) :
    let t := execute twiceStart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 6#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = 8#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [twiceStart_bytes,twiceStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .r15 _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem twiceNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-48#64)) = true) :
    let t := execute twiceNext s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.regs.get .r15 + (-1#64) ≠ 0#64 then (-48#64) else 6#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 + (-1#64) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [twiceNext_bytes,twiceNextOps,execute,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem restart_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-416#64)) = true) :
    let t := execute restart s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (-416#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r8 = s.mem.readSize .q (s.regs.get .rsp + 8#64) + (-1#64) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [restart_bytes,restartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 _ (by exact live) rfl]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem success_effect (s : Cpu) (live : s.ms = none) :
    let t := execute success s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + 2#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rax = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [success_bytes,successOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,BitVec.sub_eq_add_neg,Flags.sub,Flags.subResult,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

#print axioms twiceNext_effect
end Crypto.Kzg.G1Lincomb.X86_64
