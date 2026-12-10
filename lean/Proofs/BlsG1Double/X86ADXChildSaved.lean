import Proofs.BlsFpAdd.X86StandardEqual
import Proofs.BlsFpSub.X86StandardEqual

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Double.Standard.X86_64.ADX.SavedAdd

open X86 Crypto.ChaCha20.X86_64 Crypto.X86_64
open Crypto.BlsFpAdd.X86_64.Standard

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

theorem program_end (s : Cpu) : execute program s = step returnInstr (step zeroStatus (execute body s)) := by
  have shape : program = body ++ [zeroStatus, returnInstr] := by simp [program, body, code, List.append_assoc]
  rw [shape]
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem return_preserves (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

set_option maxRecDepth 8192 in
private theorem prefix_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute entryMoves s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  change (execute [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s).regs.get (savedReg i) = _
  fin_cases i <;>
    simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.step_mov,
      live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Crypto.X86_64.savedReg, Regs.get_set_ne]

private theorem zero_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (step zeroStatus s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Crypto.X86_64.savedReg, Regs.get_set_ne]

theorem saved_registers (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let mid := execute entryMoves s
  have midLive : mid.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have bodyRunning (ops : List Instr) (q : Cpu) (running : q.ms = none)
      (within : ∀ i ∈ ops, i ∈ body) : (execute ops q).ms = none := by
    induction ops generalizing q with
    | nil => exact running
    | cons i rest ih =>
      exact ih _ (body_context i (within _ (by simp)) q running).1
        (fun i hi => within i (List.mem_cons_of_mem _ hi))
  have bodyLive : (execute body mid).ms = none := bodyRunning body mid midLive (fun _ h => h)
  unfold fullCode
  simp only [execute, List.foldl_append]
  change (execute code mid).regs.get (savedReg i) = _
  rw [program_end]
  exact (return_preserves _ _ (by revert i; decide +kernel)).trans
    ((zero_saved _ bodyLive i).trans
      ((body_frame body mid midLive (fun _ h => h) _ (by revert i; decide +kernel)).trans
        (prefix_saved s live i)))

end Crypto.BlsG1Double.Standard.X86_64.ADX.SavedAdd

namespace Crypto.BlsG1Double.Standard.X86_64.ADX.SavedSub

open X86 Crypto.ChaCha20.X86_64 Crypto.X86_64
open Crypto.BlsFpSub.X86_64.Standard

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

theorem program_end (s : Cpu) : execute program s = step returnInstr (step zeroStatus (execute body s)) := by
  have shape : program = body ++ [zeroStatus, returnInstr] := by simp [program, body, code, List.append_assoc]
  rw [shape]
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem return_preserves (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

set_option maxRecDepth 8192 in
private theorem prefix_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute entryMoves s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  change (execute [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s).regs.get (savedReg i) = _
  fin_cases i <;>
    simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.step_mov,
      live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Crypto.X86_64.savedReg, Regs.get_set_ne]

private theorem zero_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (step zeroStatus s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Crypto.X86_64.savedReg, Regs.get_set_ne]

theorem saved_registers (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let mid := execute entryMoves s
  have midLive : mid.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have bodyRunning (ops : List Instr) (q : Cpu) (running : q.ms = none)
      (within : ∀ i ∈ ops, i ∈ body) : (execute ops q).ms = none := by
    induction ops generalizing q with
    | nil => exact running
    | cons i rest ih =>
      exact ih _ (body_context i (within _ (by simp)) q running).1
        (fun i hi => within i (List.mem_cons_of_mem _ hi))
  have bodyLive : (execute body mid).ms = none := bodyRunning body mid midLive (fun _ h => h)
  unfold fullCode
  simp only [execute, List.foldl_append]
  change (execute program mid).regs.get (savedReg i) = _
  rw [program_end]
  exact (return_preserves _ _ (by revert i; decide +kernel)).trans
    ((zero_saved _ bodyLive i).trans
      ((body_frame body mid midLive (fun _ h => h) _ (by revert i; decide +kernel)).trans
        (prefix_saved s live i)))

end Crypto.BlsG1Double.Standard.X86_64.ADX.SavedSub
