import Proofs.KzgBitReversal.X86Code
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

private theorem zero_branch_effect (s : Cpu) (r : GPR) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + (5#64 + disp)) = true) :
    let out := execute [test r, ⟨.jcc .e disp, 2⟩] s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + (if s.regs.get r = 0#64 then 5 + disp else 5) := by
  simp only [execute, test, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q r r live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + disp) = true
    rw [BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
    change canonical (s.rip + (5#64 + disp)) = true
    exact target)]
  by_cases zero : s.regs.get r = 0#64 <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q,
      live, zero, BitVec.add_assoc]

def entryGuard : List Instr := entry.drop 7
def reverseGuard : List Instr := reverseStep.take 2

theorem entry_guard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 115#64) = true) :
    let out := execute entryGuard s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + (if s.regs.get .rdx = 0#64 then 115 else 5) :=
  zero_branch_effect s .rdx 110 live target

theorem reverse_guard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 23#64) = true) :
    let out := execute reverseGuard s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + (if s.regs.get .rcx = 0#64 then 23 else 5) :=
  zero_branch_effect s .rcx 18 live target

end Crypto.KzgBitReversal.X86_64
