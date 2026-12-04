import Proofs.KzgCellIndices.X86Steps
import Proofs.KzgCellIndices.IndexWord

namespace Crypto.KzgCellIndices.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem advance_step (s : Cpu) (live : s.ms = none) :
    step advanceInput s = {s with
      regs := s.regs.set .rdi (s.regs.get .rdi + 8#64)
      flags := Flags.add .q (s.regs.get .rdi) 8#64 s.flags
      rip := s.rip + 4#64} := by
  simp [advanceInput, step, live, Cpu.stopped, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Flags.addResult, wellFormed2, Operand.isMem]

theorem decrement_step (s : Cpu) (live : s.ms = none) :
    step decrement s = {s with
      regs := s.regs.set .rsi (s.regs.get .rsi - 1#64)
      flags := Flags.sub .q (s.regs.get .rsi) 1#64 s.flags
      rip := s.rip + 4#64} := by
  rw [decrement, step_sub_reg_imm _ _ _ live]
  simp [Cpu.getReg, Value.writeView_q, Flags.subResult]

theorem advance_and_loop (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-9#64)) = true) :
    let remaining := s.regs.get .rsi - 1#64
    let out := execute [advanceInput, decrement, repeatJump] s
    out.rip = s.rip + (if remaining = 0#64 then 10 else -9) ∧
    out.regs = (s.regs.set .rdi (s.regs.get .rdi + 8#64)).set .rsi remaining ∧
    out.mem = s.mem ∧ out.ms = none := by
  let first := step advanceInput s
  let mid := step decrement first
  have advanced := advance_step s live
  have firstLive : first.ms = none := by show (step advanceInput s).ms = none; rwa [advanced]
  have firstPC : first.rip = s.rip + 4#64 := by rw [show first = _ from advanced]
  have firstRSI : first.regs.get .rsi = s.regs.get .rsi := by
    rw [show first = _ from advanced]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsi)
  have middle := decrement_step first firstLive
  have midLive : mid.ms = none := by show (step decrement first).ms = none; rwa [middle]
  have fallthrough : mid.rip + 2#64 = s.rip + 10#64 := by
    rw [show mid = _ from middle, firstPC]
    simp only [BitVec.add_assoc]
    rfl
  have jump : mid.rip + 2#64 + (-19#64) = s.rip + (-9#64) := by
    rw [fallthrough, BitVec.add_assoc]
    rfl
  have flag : Cc.ne.eval mid.flags = !(decide (s.regs.get .rsi - 1#64 = 0#64)) := by
    rw [show mid = _ from middle, firstRSI]
    by_cases finished : s.regs.get .rsi - 1#64 = 0#64 <;>
      simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, finished]
  change (step repeatJump mid).rip = _ ∧ (step repeatJump mid).regs = _ ∧
    (step repeatJump mid).mem = _ ∧ (step repeatJump mid).ms = _
  unfold repeatJump
  rw [step_jcc _ _ midLive (fun _ => by rwa [jump]), flag, jump, fallthrough]
  rw [show mid = _ from middle, firstRSI, show first = _ from advanced]
  by_cases finished : s.regs.get .rsi - 1#64 = 0#64 <;> simp [finished, live]

end Crypto.KzgCellIndices.X86_64
