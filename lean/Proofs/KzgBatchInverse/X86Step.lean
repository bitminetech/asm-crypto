import Proofs.Poly1305.X86Emit
import Proofs.KzgBatchInverse.X86Copy

namespace Crypto.Kzg.BatchInverse.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩

theorem step_bytes :
    forwardStep = [⟨.bin .add .q (.reg .r13) (.imm 1#64),4⟩,⟨.jmp (.rel (-139#64)),5⟩] ∧
    backJump = [⟨.jmp (.rel (-175#64)),5⟩] ∧
    skipZero = [zeroStatus,saveWord .r15 0 .rax 3,saveWord .r15 8 .rax 4,
      saveWord .r15 16 .rax 4,saveWord .r15 24 .rax 4,⟨.jmp (.rel (-63#64)),2⟩] := by decide +kernel

theorem step_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 130#64) = true) :
    let t := execute forwardStep s
    t.regs = s.regs.set .r13 (s.regs.get .r13 + 1#64) ∧ t.rip = s.rip - 130#64 ∧
      t.mem = s.mem ∧ t.ms = none := by
  have pc : s.rip + 4#64 + 5#64 + (-139#64) = s.rip - 130#64 := by bv_omega
  simp only [step_bytes.1,execute,List.foldl_cons,List.foldl_nil]
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live (by decide),step_jmp_rel _ (by exact live) (by
    change canonical (s.rip + 4#64 + 5#64 + (-139#64)) = true
    rwa [pc])]
  simp [Crypto.Poly1305.ARM64.word_add_result,Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,live,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem back_jump (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 170#64) = true) :
    execute backJump s = {s with rip := s.rip - 170#64} := by
  have pc : s.rip + 5#64 + (-175#64) = s.rip - 170#64 := by bv_omega
  simp only [step_bytes.2.1,execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ live (by rwa [pc])]
  simp [Cpu.setRip,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem zero_status_step (s : Cpu) (live : s.ms = none) :
    step zeroStatus s =
      {s with
        regs := s.regs.set .rax 0
        rip := s.rip+2#64
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  rw [zeroStatus,step_xor_reg_reg .d .rax .rax live]
  simp [show Value.trunc .d 0#64 = 0#64 from rfl,show ∀ v, Value.writeView .d v 0#64 = 0#64 from fun _ => rfl]

theorem clear_output (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 44#64) = true) :
    let t := execute skipZero s
    t.regs = s.regs.set .rax 0 ∧ t.rip = s.rip - 44#64 ∧
      byteView t.mem = writeWords (byteView s.mem) (s.regs.get .r15) (fun _ => 0) 4 ∧ t.ms = none := by
  have pc : s.rip + 2#64 + 3#64 + 4#64 + 4#64 + 4#64 + 2#64 + (-63#64) = s.rip - 44#64 := by bv_omega
  simp only [step_bytes.2.2,execute,List.foldl_cons,List.foldl_nil]
  rw [zero_status_step _ live,save_word_effect _ _ 0 _ _ (by exact live),
    save_word_effect _ _ 8 _ _ (by exact live),save_word_effect _ _ 16 _ _ (by exact live),
    save_word_effect _ _ 24 _ _ (by exact live),step_jmp_rel _ (by exact live) (by
      change canonical (s.rip + 2#64 + 3#64 + 4#64 + 4#64 + 4#64 + 2#64 + (-63#64)) = true
      rwa [pc])]
  simp (config := {decide := true}) [writeWords,byteView_write64,live,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
