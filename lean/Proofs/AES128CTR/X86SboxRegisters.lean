import Proofs.AES128CTR.X86SboxFrame

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def keepsRegister (r : GPR) (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov _ (.reg dst false) (.reg _ false) => decide (dst ≠ r)
  | .mov _ (.reg dst false) (.imm _) => decide (dst ≠ r)
  | .mov _ (.reg dst false) (.mem ea) => decide (dst ≠ r) && !ea.lock
  | .mov _ (.mem ea) (.reg _ false) | .mov _ (.mem ea) (.imm _) => !ea.lock
  | .bin .xor _ (.mem ea) (.reg _ false) => !ea.lock
  | .bin .and _ (.reg dst false) src | .bin .xor _ (.reg dst false) src => decide (dst ≠ r) && !src.locked
  | .un .not _ (.reg dst false) | .un .dec _ (.reg dst false) => decide (dst ≠ r)
  | .bswap _ dst => decide (dst ≠ r)
  | .jcc .. => true
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem keeps_register (s : Cpu) (r : GPR) (instruction : Instr)
    (check : keepsRegister r instruction = true) : (step instruction s).regs.get r = s.regs.get r := by
  by_cases live : s.ms = none
  · rcases instruction with ⟨op, width⟩
    cases op <;> simp only [keepsRegister, Bool.false_eq_true] at check
    · rename_i size dst src
      cases dst <;> cases src <;> try simp only [Bool.false_eq_true] at check
      · rename_i dst hi src srcHi
        cases hi <;> cases srcHi <;> try simp only [Bool.false_eq_true] at check
        rw [step_mov_reg_reg _ _ _ live]
        exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true check)
      · rename_i dst hi ea
        cases hi <;> simp (config := {failIfUnchanged := false}) only [Bool.false_eq_true, Bool.and_eq_true] at check
        rw [step_mov_reg_mem _ _ _ live (by simpa using check.2)]
        exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true check.1)
      · rename_i dst hi word
        cases hi <;> try simp only [Bool.false_eq_true] at check
        rw [step_mov_reg_imm _ _ _ live]
        exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true check)
      · rename_i ea src hi
        cases hi <;> try simp only [Bool.false_eq_true] at check
        rw [step_mov_mem_reg _ _ _ live (by simpa using check)]
      · rename_i ea value
        have unlocked : ea.lock = false := by simpa using check
        simp [X86.step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand,
          Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]
    · rename_i kind size dst src
      cases kind <;> cases dst <;> try simp only [Bool.false_eq_true] at check
      all_goals
        first
        | rename_i dst hi
          cases hi <;> simp (config := {failIfUnchanged := false}) only [Bool.false_eq_true, Bool.and_eq_true] at check
          first | rw [step_and_reg_op _ _ _ _ live (by simpa using check.2)]
                | rw [step_xor_reg_op _ _ _ _ live (by simpa using check.2)]
          exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true check.1)
        | rename_i ea
          cases src <;> try simp only [Bool.false_eq_true] at check
          rename_i src high
          cases high <;> simp (config := {failIfUnchanged := false}) only [Bool.false_eq_true, Bool.not_eq_true'] at check
          simp [X86.step, Cpu.stopped, live, check, wellFormed2, Operand.isMem, Cpu.readOperand,
            Cpu.writeOperand, Cpu.writeMem, Cpu.setFlags, Cpu.setRip, Cpu.undefBit]
    · rename_i kind size dst
      cases kind <;> cases dst <;> try simp only [Bool.false_eq_true] at check
      all_goals
        rename_i dst hi
        cases hi <;> try simp only [Bool.false_eq_true] at check
        first | rw [step_not_reg _ _ live] | rw [step_dec_reg _ _ live]
        exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true check)
    · simp only [X86.step, Cpu.stopped, live, Option.isSome_none, Op.lockIllegal, Op.anyLocked,
        Bool.false_and, Bool.false_eq_true, if_false, Cpu.setRipChecked, Cpu.setRip, Cpu.halt]
      split
      · split <;> rfl
      · rfl
    · rename_i size dst
      have different : dst ≠ r := of_decide_eq_true check
      cases size <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.halt, Regs.get_set_ne, different]
  · have stopped : s.stopped = true := by
      cases h : s.ms with
      | none => exact (live h).elim
      | some reason => simp [Cpu.stopped, h]
    simp [X86.step, stopped]

private theorem execute_keeps_register (s : Cpu) (r : GPR) (code : List Instr) (safe : code.all (keepsRegister r) = true) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (ih (step first s) safe.2).trans (keeps_register s r first safe.1)

private theorem execute_register_fold {α} (run : Cpu → α → Cpu) (r : GPR) (items : List α)
    (s : Cpu) (frame : ∀ t item, (run t item).regs.get r = t.regs.get r) :
    (items.foldl run s).regs.get r = s.regs.get r := by
  induction items generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (run s i)).trans (frame s i)

private theorem sbox_multiply_keeps (s : Cpu) (r : GPR) (offset count : Nat)
    (body : (multiplyBody offset).all (keepsRegister r) = true)
    (branch : (multiplyBranch offset).all (keepsRegister r) = true) :
    (runMultiplication s offset count).regs.get r = s.regs.get r := by
  unfold runMultiplication
  apply execute_register_fold
  intro t _
  exact (execute_keeps_register _ r (multiplyBranch offset) branch).trans (execute_keeps_register t r (multiplyBody offset) body)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem sbox_operation_keeps (s : Cpu) (r : GPR) (reg : r = .rbx ∨ r = .rbp) (op : SboxOperation) :
    (runSboxOperation s op).regs.get r = s.regs.get r := by
  rcases reg with rfl | rfl <;> cases op
  all_goals
    first
    | (apply execute_keeps_register; decide +kernel)
    | (rename_i slot; apply execute_keeps_register; fin_cases slot <;> decide +kernel)
    | (rename_i slot
       refine (sbox_multiply_keeps _ _ _ 8 ?_ ?_).trans (execute_keeps_register _ _ multiplyPrep (by decide +kernel))
       all_goals fin_cases slot <;> decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem sbox_body_keeps_nonvolatile (s : Cpu) (r : GPR) (reg : r = .rbx ∨ r = .rbp) :
    (executeSboxBody s).regs.get r = s.regs.get r := by
  have started : (initializeSbox s).regs.get r = s.regs.get r := by
    unfold initializeSbox
    apply execute_register_fold
    intro t i
    apply execute_keeps_register
    rcases reg with rfl | rfl <;> fin_cases i <;> decide +kernel
  have core : (executeSboxCore (initializeSbox s)).regs.get r = (initializeSbox s).regs.get r := by
    unfold executeSboxCore
    exact execute_register_fold runSboxOperation r _ _ (fun t op => sbox_operation_keeps t r reg op)
  have final : (executeSboxBody s).regs.get r = (executeSboxCore (initializeSbox s)).regs.get r := by
    unfold executeSboxBody
    apply execute_register_fold
    intro t i
    apply execute_keeps_register
    rcases reg with rfl | rfl <;> fin_cases i <;> decide +kernel
  exact final.trans (core.trans started)

end Crypto.AES128CTR.X86_64
