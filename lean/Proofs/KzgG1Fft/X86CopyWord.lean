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

set_option maxHeartbeats 4800000

def CopyKept (s t : Cpu) : Prop :=
  t.ms = none ∧
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15

theorem copy_start (s : Cpu) (live : s.ms = none) :
    let t := execute copyStart s
    CopyKept s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 6#64 ∧
    t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp) ∧ t.regs.get .rcx = 0#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [copyStart_bytes,copyStartOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [CopyKept,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]

theorem copy_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    let t := execute copy s
    CopyKept s t ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rdx + s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rsp + (s.regs.get .rcx + 160#64))) ∧
    t.regs.get .rdx = s.regs.get .rdx ∧ t.regs.get .rcx = s.regs.get .rcx + 8#64 ∧
    t.rip = (if s.regs.get .rcx + 8#64 < 144#64 then s.rip else s.rip + 25#64) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [copy_bytes,copyOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_mem_reg .q _ .rax (by exact live) rfl,
    step_add_operand _ _ _ _ (by exact live) (by decide)]
  simp (config := {decide := true}) [CopyKept,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all


#print axioms copy_effect
end Crypto.Kzg.G1Fft.X86_64
