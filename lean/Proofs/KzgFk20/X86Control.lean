import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgFk20.X86Operations

namespace Crypto.Kzg.Fk20.X86_64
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


theorem cmpCount (s : Cpu) (live : s.ms = none) (x : Val) (len : Nat) :
    step ⟨.bin .cmp .q (.reg .r15) (.imm x),len⟩ s =
      (s.setFlags (Flags.sub .q (s.regs.get .r15) x s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,live]

theorem linearNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-103#64)) = true) :
    Control s (execute linearNext s) (if s.regs.get .r15 + 1#64 < 64#64 then (-103#64) else 10#64)
      (s.regs.get .r14) (s.regs.get .r15 + 1#64) (s.regs.get .r13) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [linearNext_bytes,linearNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    cmpCount _ (by exact live) _ _,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 4#64 + 2#64 + (-113#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem padNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-176#64)) = true) :
    Control s (execute padNext s) (if s.regs.get .r15 + 1#64 < 128#64 then (-176#64) else 17#64)
      (s.regs.get .r14) (s.regs.get .r15 + 1#64) (s.regs.get .r13) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [padNext_bytes,padNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    cmpCount _ (by exact live) _ _,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 7#64 + 6#64 + (-193#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

theorem compressNext_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-27#64)) = true) :
    Control s (execute compressNext s) (if s.regs.get .r15 + 1#64 < 128#64 then (-27#64) else 13#64)
      (s.regs.get .r14) (s.regs.get .r15 + 1#64) (s.regs.get .r13) (s.regs.get .rbp) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [compressNext_bytes,compressNextOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ (by exact live) (by decide),
    cmpCount _ (by exact live) _ _,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 7#64 + 2#64 + (-40#64)) = true
      simpa only [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [Control,live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Ea.offset,fromReg,
    step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all


end Crypto.Kzg.Fk20.X86_64
