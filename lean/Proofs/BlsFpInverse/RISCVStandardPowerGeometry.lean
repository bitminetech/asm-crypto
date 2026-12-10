import Proofs.BlsFpInverse.RISCVStandardInvocation
import Proofs.BlsFpSqrt.RISCVPowerView

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Mul.RISCV64 (view)

def powerScope (base : Addr) (s : CPU) : BorrowScope :=
  Crypto.BlsFpPow.RISCV64.Standard.scope (powAt base) (powerEntry s)

noncomputable def narrowedEntry (base : Addr) (s : CPU) : CPU := view (powerScope base s) (powerEntry s)

theorem exclusive_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (powerScope base c.cpu).exclusive p → (scope base c.cpu).exclusive p := by
  intro held
  rcases held with out | stack
  · exact .inl (power_output c.cpu ▸ out)
  · exact .inr (power_spill_inside c p stack)

theorem power_separated {base : Addr} (c : Invocation base) (p : Addr)
    (owns : (powerScope base c.cpu).exclusive p) : ¬(powerScope base c.cpu).shared p := by
  intro held
  apply c.separated p (exclusive_inside c p owns)
  change (powerArea base).Contains p ∨ (productArea base).Contains p ∨ (poolArea base).Contains p ∨
    (oneArea base).Contains p ∨ (Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry c.cpu)).Contains p ∨
    ((Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry c.cpu)).Contains p ∧
      ¬(Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry c.cpu)).Contains p) at held
  rw [power_exponent c, power_input c.cpu] at held
  exact .inr (held.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right And.left)))))

theorem power_link {base : Addr} (c : Invocation base) : (powerEntry c.cpu).reg 1#5 = base + 50#64 := by
  rw [powerEntry, pc_reg]
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (1#5 : Crypto.RISCV64.Reg) ≠ 0), if_pos rfl, c.pc]

theorem power_pc {base : Addr} (c : Invocation base) : (powerEntry c.cpu).pc = powAt base := by
  change powAt c.cpu.pc = powAt base
  rw [c.pc]

private theorem pc_mem (s : CPU) (pc : Addr) : ({s with pc := pc} : CPU).mem = s.mem := rfl

theorem power_memory (s : CPU) : (powerEntry s).mem = (entered s).mem := by
  rw [powerEntry, pc_mem, Crypto.RISCV64.memory_put]

theorem prelude_permissions (s : CPU) (p : Addr) : (powerEntry s).mem.perm p = s.mem.perm p := by
  rw [power_memory, (prepare s).memory, Crypto.HMACSHA256.ARM64.writeWords_perm]

end Crypto.BlsFpInverse.RISCV64.Standard
