import Proofs.KzgFft.X86Indices

namespace Crypto.Kzg.Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.ChaCha20.X86_64 (fromReg)

def Control (s t : Cpu) (offset depth stride : BitVec 64) (memory : Mem) : Prop :=
  t.ms = none ∧ t.mem = memory ∧ t.rip = s.rip + offset ∧
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = depth ∧
  t.regs.get .r15 = stride

theorem start_effect (s : Cpu) (live : s.ms = none) :
    Control s (execute start s) 9#64
      (0#64) (s.regs.get .rbp >>> 1) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [start_bytes,startOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live,
    step_mov_reg_reg _ _ _ (by exact live),
    step_shift_reg_nonzero .shr .q _ _ (by exact live) (by decide)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem stageGuard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 251#64) = true) :
    Control s (execute stageGuard s) (if s.regs.get .r15 = 0#64 then 251#64 else 9#64)
      (s.regs.get .r14) (s.regs.get .r15) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [stageGuard_bytes,stageGuardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 3#64 + 6#64 + (242#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    Control s (execute reset s) 9#64
      (s.regs.get .r14) (s.regs.get .r15) (s.mem.writeSize .q (counter s) (0#64)) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [reset_bytes,resetOps,execute,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem pairNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-192#64)) = true) :
    Control s (execute pairNext s) (if index s + 1#64 < (s.regs.get .rbp >>> 1) then (-192#64) else 29#64)
      (s.regs.get .r14) (s.regs.get .r15) (s.mem.writeSize .q (counter s) (index s + 1#64)) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [pairNext_bytes,pairNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,
    step_add_operand _ _ _ _ (by exact live) (by decide),
    step_mov_mem_reg _ _ _ (by exact live) rfl,
    step_mov_reg_reg _ _ _ (by exact live),
    step_shift_reg_nonzero .shr .q _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 5#64 + 4#64 + 5#64 + 3#64 + 3#64 + 3#64 + 6#64 + (-221#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem stageNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-239#64)) = true) :
    Control s (execute stageNext s) (-239#64)
      (s.regs.get .r14 + 1#64) (s.regs.get .r15 >>> 1) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [stageNext_bytes,stageNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    step_shift_reg_nonzero .shr .q _ _ (by exact live) (by decide),
    step_jmp_rel _ (by exact live) (by
      change canonical (s.rip + 4#64 + 3#64 + 5#64 + (-251#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem inverseGuard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 144#64) = true) :
    Control s (execute inverseGuard s) (if s.regs.get .r13 = 0#64 then 144#64 else 9#64)
      (s.regs.get .r14) (s.regs.get .r15) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [inverseGuard_bytes,inverseGuardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 3#64 + 6#64 + (135#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem scaleStart_effect (s : Cpu) (live : s.ms = none) :
    Control s (execute scaleStart s) 3#64
      (0#64) (s.regs.get .r15) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scaleStart_bytes,scaleStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem scaleNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-68#64)) = true) :
    Control s (execute scaleNext s) (if s.regs.get .r14 + 1#64 < s.regs.get .rbp then (-68#64) else 9#64)
      (s.regs.get .r14 + 1#64) (s.regs.get .r15) (s.mem) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [scaleNext_bytes,scaleNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    step_cmp_reg_reg _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 3#64 + 2#64 + (-77#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,index,counter,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

end Crypto.Kzg.Fft.X86_64
