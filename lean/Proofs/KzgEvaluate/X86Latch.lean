import Proofs.KzgEvaluate.X86Operations
import Proofs.KzgBatchInverse.X86Step
import Proofs.Poly1305.X86MacFragments

namespace Crypto.Kzg.Evaluate.X86_64
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect saveWord save_word_effect step_add_operand)

def counter (s : Cpu) := s.regs.get .rsp + 32#64
def index (s : Cpu) := s.mem.readSize .q (counter s)

theorem compareLimit (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64),7⟩ s =
      {s with flags := Flags.sub .q (s.regs.get .rcx) 4096#64 s.flags, rip := s.rip + 7#64} := by
  simp [step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem]

theorem scanNext_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 173#64) = true) :
    let i := index s + 1#64
    let t := execute scanNext s
    t.regs = s.regs.set .rcx i ∧ t.mem = s.mem.writeSize .q (counter s) i ∧
      t.rip = s.rip + (if i < 4096#64 then (-173#64) else 27#64) ∧ t.ms = none := by
  have code : scanNext = [loadWord .rcx .rsp 32 5,⟨.bin .add .q (.reg .rcx) (.imm 1#64),4⟩,
      saveWord .rsp 32 .rcx 5,⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64),7⟩,
      ⟨.jcc .b (-200#64),6⟩] := by decide +kernel
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_add_operand _ _ _ _ (by exact live) (by decide),
    save_word_effect _ _ _ _ _ (by exact live), compareLimit _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 5#64 + 4#64 + 5#64 + 7#64 + 6#64 + (-200#64)) = true
      simpa only [BitVec.add_assoc,BitVec.sub_eq_add_neg] using target)]
  simp (config := {decide := true}) [index,counter,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,live]
  split <;> simp_all

theorem next_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 25#64) = true) :
    let i := index s + 1#64
    let t := execute next s
    t.regs = s.regs.set .rcx i ∧ t.mem = s.mem.writeSize .q (counter s) i ∧
      t.rip = s.rip + (if i < 4096#64 then (-25#64) else 23#64) ∧ t.ms = none := by
  have code : next = [loadWord .rcx .rsp 32 5,⟨.bin .add .q (.reg .rcx) (.imm 1#64),4⟩,
      saveWord .rsp 32 .rcx 5,⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64),7⟩,
      ⟨.jcc .b (-48#64),2⟩] := by decide +kernel
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_add_operand _ _ _ _ (by exact live) (by decide),
    save_word_effect _ _ _ _ _ (by exact live), compareLimit _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 5#64 + 4#64 + 5#64 + 7#64 + 2#64 + (-48#64)) = true
      simpa only [BitVec.add_assoc,BitVec.sub_eq_add_neg] using target)]
  simp (config := {decide := true}) [index,counter,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,live]
  split <;> simp_all

theorem advance_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 106#64) = true) :
    let i := index s + 1#64
    let t := execute advance s
    t.regs = s.regs.set .rcx i ∧ t.mem = s.mem.writeSize .q (counter s) i ∧
      t.rip = s.rip + (if i < 4096#64 then (-106#64) else 27#64) ∧ t.ms = none := by
  have code : advance = [loadWord .rcx .rsp 32 5,⟨.bin .add .q (.reg .rcx) (.imm 1#64),4⟩,
      saveWord .rsp 32 .rcx 5,⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64),7⟩,
      ⟨.jcc .b (-133#64),6⟩] := by decide +kernel
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_add_operand _ _ _ _ (by exact live) (by decide),
    save_word_effect _ _ _ _ _ (by exact live), compareLimit _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 5#64 + 4#64 + 5#64 + 7#64 + 6#64 + (-133#64)) = true
      simpa only [BitVec.add_assoc,BitVec.sub_eq_add_neg] using target)]
  simp (config := {decide := true}) [index,counter,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,live]
  split <;> simp_all

end Crypto.Kzg.Evaluate.X86_64
