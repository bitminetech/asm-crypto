import Proofs.X25519MulA24.X86Equal

namespace Crypto.X25519.MulA24.X86_64.LadderFrame

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.X25519.MulA24.X86_64

local instance : LawfulBEq GPR where
  rfl := by intro r; cases r <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem body_context (i : Instr) (member : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r ∉ clobbers, (step i s).regs.get r = s.regs.get r := by
  have preserve (j : GPR) (saved : j ∉ clobbers) : j ≠ .rax ∧ j ≠ .rcx ∧ j ≠ .rdx ∧
      j ≠ .r8 ∧ j ≠ .r9 ∧ j ≠ .r10 ∧ j ≠ .r11 := by
    simpa [clobbers] using saved
  simp only [body, scale, firstProduct, middleProduct, highProduct,
    Crypto.X25519.Add.X86_64.foldWords, Crypto.X25519.Add.X86_64.stores, List.cons_append,
    List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals
    refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.writeMem,
        Cpu.undefBit, imulrEncodable, mov, add, adcHigh, umul, factorMove, multiplyTop, loadWord, saveWord,
        Crypto.X25519.Add.X86_64.foldLow, Crypto.X25519.Add.X86_64.captureCarry,
        Crypto.X25519.Add.X86_64.restrictCarry]
    · intro r saved
      obtain ⟨ha, hc, hd, h8, h9, h10, h11⟩ := preserve r saved
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.writeMem,
        Cpu.undefBit, imulrEncodable, mov, add, adcHigh, umul, factorMove, multiplyTop, loadWord, saveWord,
        Crypto.X25519.Add.X86_64.foldLow, Crypto.X25519.Add.X86_64.captureCarry,
        Crypto.X25519.Add.X86_64.restrictCarry, Regs.get_set_ne,
        ha, hc, hd, h8, h9, h10, h11, Ne.symm ha, Ne.symm hc, Ne.symm hd, Ne.symm h8, Ne.symm h9,
        Ne.symm h10, Ne.symm h11]

theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r kept)

end Crypto.X25519.MulA24.X86_64.LadderFrame
