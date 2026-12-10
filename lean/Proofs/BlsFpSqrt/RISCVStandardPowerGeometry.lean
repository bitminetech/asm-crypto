import Proofs.BlsFpSqrt.RISCVStandardPrelude
import Proofs.BlsFpSqrt.RISCVStandardPowerView

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)

private theorem pc_keeps_reg (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    ({ s with pc := pc } : CPU).reg r = s.reg r := rfl

private theorem jal_keeps_reg (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg) (different : r ≠ 1#5) :
    (entryState base 0 s).reg r = s.reg r := by
  rw [entryState, pc_keeps_reg]
  rw [Crypto.RISCV64.reg_put, if_neg different]
  split
  · rename_i zero
    rw [zero]
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem power_stack {base : Addr} (c : Invocation base) :
    (powerEntry base c.cpu).reg 2#5 = c.cpu.reg 2#5 - 208#64 :=
  (jal_keeps_reg base (entered c.cpu) 2#5 (by decide)).trans (prepare c.cpu).stack

theorem power_frame {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.fullStack (powerEntry base c.cpu) = regionSlice (frame c.cpu) 0 1008 := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.fullStack
  rw [power_stack]
  change Region.mk (c.cpu.reg 2#5 - 208#64 - 1008#64) 1008 =
    Region.mk (c.cpu.reg 2#5 - 1216#64 + 0#64) 1008
  congr 1
  bv_omega

private theorem call_preserves {base : Addr} (s : CPU) (r : Crypto.RISCV64.Reg) (different : r ≠ 1#5) :
    (powerEntry base s).reg r = (entered s).reg r := jal_keeps_reg base (entered s) r different

theorem power_input {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry base c.cpu) = inputArea c.cpu := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.inputArea
  rw [call_preserves _ 10#5 (by decide), (prepare c.cpu).input]
  rfl

theorem power_output {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry base c.cpu) = candidateArea c.cpu := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.outputArea
  rw [call_preserves _ 12#5 (by decide), (prepare c.cpu).candidate, ← candidate_address]
  rfl

theorem power_exponent {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry base c.cpu) = exponentArea base := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.exponentArea
  rw [call_preserves _ 11#5 (by decide), (prepare c.cpu).exponent, c.pc]
  rfl

private theorem jal_link (base : Addr) (s : CPU) :
    (entryState base 0 s).reg 1#5 = returnAddress base 0 := by
  rw [entryState, pc_keeps_reg]
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (1#5 : BitVec 5) ≠ 0), if_pos rfl]

theorem power_link {base : Addr} (c : Invocation base) :
    (powerEntry base c.cpu).reg 1#5 = base + 48#64 := by
  rw [powerEntry, jal_link]
  change base + 44#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

def powerScope (base : Addr) (s : CPU) : BorrowScope :=
  Crypto.BlsFpPow.RISCV64.Standard.scope (calleeBase base 0) (powerEntry base s)

noncomputable def narrowedEntry (base : Addr) (s : CPU) : CPU := view (powerScope base s) (powerEntry base s)

theorem power_frame_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (Crypto.BlsFpPow.RISCV64.Standard.fullStack (powerEntry base c.cpu)).Contains p) :
    (frame c.cpu).Contains p := by
  rw [power_frame] at held
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 1008 ≤ 1216; decide) _ held

theorem power_output_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry base c.cpu)).Contains p) :
    (frame c.cpu).Contains p := by
  rw [power_output] at held
  exact regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide) _ held

theorem power_exclusive_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (powerScope base c.cpu).exclusive p) : (frame c.cpu).Contains p :=
  held.elim (power_output_inside c p) (power_frame_inside c p)

theorem power_pool (base : Addr) : Crypto.BlsFpPow.RISCV64.Standard.poolArea (calleeBase base 0) = poolArea base := by
  rw [Crypto.BlsFpPow.RISCV64.Standard.poolArea, child_base]
  rfl

theorem power_child_code (base : Addr) :
    Crypto.BlsFpPow.RISCV64.Standard.childArea (calleeBase base 0) = imageArea base .multiply := by
  rw [Crypto.BlsFpPow.RISCV64.Standard.childArea, child_base]
  rfl

theorem power_separated {base : Addr} (c : Invocation base) (p : Addr)
    (owns : (powerScope base c.cpu).exclusive p) : ¬(powerScope base c.cpu).shared p := by
  intro found
  have inside := power_exclusive_inside c p owns
  change (powerArea base).Contains p ∨
    (Crypto.BlsFpPow.RISCV64.Standard.childArea (calleeBase base 0)).Contains p ∨
    (Crypto.BlsFpPow.RISCV64.Standard.poolArea (calleeBase base 0)).Contains p ∨
    (oneArea base).Contains p ∨
    (Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry base c.cpu)).Contains p ∨
    ((Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry base c.cpu)).Contains p ∧
      ¬(Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry base c.cpu)).Contains p) at found
  rw [power_child_code, power_pool, power_exponent, power_input] at found
  rcases found with wrapper | mul | pool | one | exponent | input
  · exact c.separated p (.inr inside) (.inr (.inl wrapper))
  · exact c.separated p (.inr inside) (.inl ⟨.multiply, mul⟩)
  · exact c.separated p (.inr inside) (.inr (.inr (.inr (.inl pool))))
  · exact c.separated p (.inr inside) (.inr (.inr (.inr (.inr (.inl one)))))
  · exact c.separated p (.inr inside) (.inr (.inr (.inl exponent)))
  · exact c.stackInput p ⟨inside, input.1⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
