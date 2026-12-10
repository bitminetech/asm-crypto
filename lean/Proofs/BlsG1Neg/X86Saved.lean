import Proofs.BlsG1Neg.X86SerialReturn

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem prepared_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx)
    (di : r ≠ .rdi) (si : r ≠ .rsi) (sp : r ≠ .rsp) :
    (prepared s).regs.get r = s.regs.get r := by
  have first := coordinate_copy (entered s) 0 3 ((entry_public s).2.2.2.2.trans live)
  have second := coordinate_copy (firstCopy s) 96 4 first.live
  have third := staged_copy (secondCopy s) second.live
  have args : (prepared s).regs.get r = (staged s).regs.get r := by
    simp [prepared, argsState, Regs.get_set_ne, Ne.symm di, Ne.symm si]
  have enter : (entered s).regs.get r = s.regs.get r :=
    Regs.get_set_ne _ _ _ _ (Ne.symm sp)
  exact args.trans ((third.kept r a c d).trans ((second.kept r a c d).trans ((first.kept r a c d).trans enter)))

open Crypto.BlsFpNeg.X86_64.Standard
  (fullCode entryMoves body zeroStatus clobbers body_frame prefix_preserves body_serial clear_step)

private theorem ret_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (sp : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  simp [returnInstr, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.halt,
    Regs.get_set_ne, Ne.symm sp]
  split
  · exact Regs.get_set_ne _ _ _ _ (Ne.symm sp)
  · rfl

set_option maxRecDepth 8192 in
private theorem child_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (a : r ≠ .rax) (di : r ≠ .rdi) (si : r ≠ .rsi) (sp : r ≠ .rsp)
    (kept : r ∉ clobbers) : (execute fullCode s).regs.get r = s.regs.get r := by
  let entered := execute entryMoves s
  let calculated := execute body entered
  have enteredLive : entered.ms = none := (Crypto.BlsFpNeg.X86_64.Standard.prefix_effect s live).2.2.2.2.1
  have calculatedLive : calculated.ms = none := by
    have general (ops : List Instr) (initial : Cpu) (active : initial.ms = none)
        (within : ∀ i ∈ ops, i ∈ body) : (execute ops initial).ms = none := by
      induction ops generalizing initial with
      | nil => exact active
      | cons i tail ih =>
        have head := Crypto.BlsFpNeg.X86_64.Standard.body_context i (within _ (by simp)) initial active
        exact ih (step i initial) head.1 (fun j hit => within j (List.mem_cons_of_mem _ hit))
    exact general _ _ enteredLive (fun _ hit => hit)
  have clear := clear_step calculated calculatedLive
  have clearing : (step zeroStatus calculated).regs.get r = calculated.regs.get r := by
    rw [clear.2.2.2]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm a)
  simp only [fullCode, execute_append]
  change (step returnInstr (step zeroStatus calculated)).regs.get r = _
  exact (ret_keeps _ clear.1 r sp).trans (clearing.trans
    ((body_frame _ entered enteredLive (fun _ hit => hit) r kept).trans
      (prefix_preserves s live r a di si)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem Invocation.savedRegisters {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (i : Fin 6) : (complete accelerated c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  have child := c.childSerial
  have returnAddress : (afterFp accelerated c.cpu).regs.get .rsp + 56#64 = c.cpu.regs.get .rsp := by
    rw [child.2.2.2.1]
    simp [stageAddress, BitVec.sub_add_cancel]
  have canon : canonical ((afterFp accelerated c.cpu).mem.readSize .q
      ((afterFp accelerated c.cpu).regs.get .rsp + 56#64)) = true := by
    rw [returnAddress, c.outerLink]
    exact c.returnCanonical
  have done := frame_exit (afterFp accelerated c.cpu) child.2.1 canon
  change Returned _ (complete accelerated c.cpu) at done
  rw [done.saved]
  have callLive := (call_public accelerated base c.cpu c.pc c.live c.childCanonical).2.2.2.2.2
  have keep (r : GPR) (a : r ≠ .rax) (rcx : r ≠ .rcx) (rdx : r ≠ .rdx)
      (di : r ≠ .rdi) (si : r ≠ .rsi) (sp : r ≠ .rsp)
      (kept : r ∉ clobbers) : (afterFp accelerated c.cpu).regs.get r = c.cpu.regs.get r := by
    have jump : (called accelerated c.cpu).regs.get r = (prepared c.cpu).regs.get r := by
      rw [call_effect accelerated base c.cpu c.pc c.live c.childCanonical]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm sp)
    exact (child_keeps _ callLive r a di si sp kept).trans
      (jump.trans (prepared_keeps c.cpu c.live r a rcx rdx di si sp))
  obtain ⟨i, bound⟩ := i
  interval_cases i <;> apply keep <;> decide +kernel +revert

#print axioms Invocation.savedRegisters
end Crypto.BlsG1Neg.X86Profiles
