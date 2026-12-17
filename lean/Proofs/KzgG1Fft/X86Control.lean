import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Fft.X86Operations

namespace Crypto.Kzg.G1Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.ChaCha20.X86_64 (fromReg)

def Control (s t : Cpu) (offset depth stride cursor : BitVec 64) (count : Val) : Prop :=
  t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + offset ∧
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = count ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = cursor ∧
  t.regs.get .r14 = depth ∧
  t.regs.get .r15 = stride

theorem start_effect (s : Cpu) (live : s.ms = none) :
    Control s (execute start s) 12#64
      (1#64) (s.regs.get .rbp >>> 1) (s.regs.get .r13) (s.regs.get .rbp >>> 1) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [start_bytes,startOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .r14 _ live,
    step_shift_reg_nonzero .shr .q _ _ (by exact live) (by decide),
    step_mov_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem stageGuard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 226#64) = true) :
    Control s (execute stageGuard s) (if s.regs.get .r15 = 0#64 then 226#64 else 9#64)
      (s.regs.get .r14) (s.regs.get .r15) (s.regs.get .r13) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [stageGuard_bytes,stageGuardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 3#64 + 6#64 + (217#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    Control s (execute reset s) 3#64
      (s.regs.get .r14) (s.regs.get .r15) (0#64) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [reset_bytes,resetOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem pairNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-190#64)) = true) :
    Control s (execute pairNext s) (if s.regs.get .r13 + 1#64 < s.regs.get .rbp then (-190#64) else 13#64)
      (s.regs.get .r14) (s.regs.get .r15) (s.regs.get .r13 + 1#64) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [pairNext_bytes,pairNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 3#64 + 6#64 + (-203#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem stageNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-215#64)) = true) :
    Control s (execute stageNext s) (-215#64)
      (s.regs.get .r14 + s.regs.get .r14) (s.regs.get .r15 >>> 1) (s.regs.get .r13) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [stageNext_bytes,stageNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    step_shift_reg_nonzero .shr .q _ _ (by exact live) (by decide),
    step_jmp_rel _ (by exact live) (by
      change canonical (s.rip + 3#64 + 3#64 + 5#64 + (-226#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

end Crypto.Kzg.G1Fft.X86_64
