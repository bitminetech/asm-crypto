import Proofs.BlsFp2Mul.X86ScalarResult
import Proofs.BlsFpAdd.X86Equal

namespace Crypto.BlsFp2Mul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.BlsFpNeg (Words)

structure CapturedRegisters (s t : Cpu) : Prop where
  out : t.regs.get .rbx = s.regs.get .rbx
  left : t.regs.get .rbp = s.regs.get .rbp
  right : t.regs.get .r12 = s.regs.get .r12

private theorem return_keeps (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

private theorem body_keeps (code : List Instr) (s : Cpu) (r : GPR) (live : s.ms = none)
    (localStep : ∀ i ∈ code, ∀ t : Cpu, t.ms = none →
      (step i t).ms = none ∧ (step i t).regs.get r = t.regs.get r) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have effect := localStep i (by simp) s live
    exact (ih (step i s) effect.1 (fun j h t => localStep j (List.mem_cons_of_mem _ h) t)).trans effect.2

set_option maxRecDepth 16000 in
theorem addition_registers (s : Cpu) (live : s.ms = none) :
    CapturedRegisters s (execute Crypto.BlsFpAdd.X86_64.code s) := by
  have keep (r : GPR) (outside : r ∉ Crypto.BlsFpAdd.X86_64.clobbers) (notStack : r ≠ .rsp) :
      (execute Crypto.BlsFpAdd.X86_64.code s).regs.get r = s.regs.get r := by
    change (execute Crypto.BlsFpAdd.X86_64.program s).regs.get r = _
    rw [Crypto.BlsFpAdd.X86_64.program_end, return_keeps _ _ notStack]
    apply body_keeps _ _ _ live
    intro i member t running
    obtain ⟨next, value⟩ := Crypto.BlsFpAdd.X86_64.body_context i member t running
    exact ⟨next, value r (Crypto.BlsFpAdd.X86_64.keeps_unclobbered i member r outside)⟩
  exact ⟨keep .rbx (by decide) (by decide), keep .rbp (by decide) (by decide), keep .r12 (by decide) (by decide)⟩

set_option maxRecDepth 16000 in
theorem subtraction_registers (s : Cpu) (live : s.ms = none) :
    CapturedRegisters s (execute Crypto.BlsFpSub.X86_64.program s) := by
  have keep (r : GPR) (outside : r ∉ Crypto.BlsFpSub.X86_64.clobbers) (notStack : r ≠ .rsp) :
      (execute Crypto.BlsFpSub.X86_64.program s).regs.get r = s.regs.get r := by
    rw [Crypto.BlsFpSub.X86_64.program_end, return_keeps _ _ notStack]
    apply body_keeps _ _ _ live
    intro i member t running
    obtain ⟨next, value⟩ := Crypto.BlsFpSub.X86_64.body_context i member t running
    exact ⟨next, value r (Crypto.BlsFpSub.X86_64.keeps_unclobbered i member r outside)⟩
  exact ⟨keep .rbx (by decide) (by decide), keep .rbp (by decide) (by decide), keep .r12 (by decide) (by decide)⟩

theorem multiplication_registers {curr out : Cpu} {answer : Words} (effect : MontgomeryResult curr out answer) :
    CapturedRegisters curr out := ⟨effect.rbx, effect.rbp, effect.r12⟩

end Crypto.BlsFp2Mul.X86_64
