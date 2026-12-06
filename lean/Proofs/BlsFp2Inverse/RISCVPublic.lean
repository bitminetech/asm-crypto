import Proofs.BlsFp2Inverse.RISCVNative

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)

structure Public (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5

theorem Public.layout {s t : CPU} (same : Public s t) : layout s = layout t := by
  change (⟨s.reg 10#5, s.reg 11#5, s.reg 2#5 - 128#64⟩ : Layout) =
     ⟨t.reg 10#5, t.reg 11#5, t.reg 2#5 - 128#64⟩
  rw [same.input, same.output, same.stack]

private theorem with_stack {s t : CPU} (same : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r inReg
  have eq : r = 2#5 := by simpa using inReg
  subst r
  exact same

theorem enter_public {s t : CPU} (same : Public s t) :
    observations enter s = observations enter t := by
  have first := sized_phase_public wrapper_windows.1 (by decide +kernel) same.pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have sp : (runDecoded allocation s).reg 2#5 = (runDecoded allocation t).reg 2#5 := by
    have a : (runDecoded allocation s).reg 2#5 = (layout s).temporary := (allocation_effect s).1
    have b : (runDecoded allocation t).reg 2#5 = (layout t).temporary := (allocation_effect t).1
    rw [a, b, same.layout]
  have pc : (runDecoded allocation s).pc = (runDecoded allocation t).pc := by
    rw [linear_run_pc allocation s (by decide +kernel), linear_run_pc allocation t (by decide +kernel), same.pc]
  have tail := sized_phase_public wrapper_windows.2.1 (by decide +kernel) pc (by
    intro r present
    exact with_stack sp r (by change r ∈ ([2#5] : List Reg) at present; exact present))
  rw [enter_partition, observations_append, observations_append, first, tail]

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations leave s = observations leave t := by
  have first := sized_phase_public wrapper_windows.2.2.1 (by decide +kernel) pc (by
    intro r present
    exact with_stack sp r (by change r ∈ ([2#5] : List Reg) at present; exact present))
  have next : (runDecoded restores s).pc = (runDecoded restores t).pc := by
    rw [linear_run_pc restores s (by decide +kernel), linear_run_pc restores t (by decide +kernel), pc]
  have last := sized_phase_public wrapper_windows.2.2.2 (by decide +kernel) next (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [leave_partition, observations_append, observations_append, first, last]

theorem setup_public (site : Site) {base : Addr} {s t : CPU}
    (pcS : s.pc = base + BitVec.ofNat 64 (setupOffset site))
    (pcT : t.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    observations (arguments site ++ [call site]) s = observations (arguments site ++ [call site]) t := by
  have equal := pcS.trans pcT.symm
  have first := sized_phase_public
    (show sizedPhaseChecked 48 [] [] (arguments site) = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) equal (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have next : (runDecoded (arguments site) s).pc = (runDecoded (arguments site) t).pc := by
    rw [(arguments_effect site s).pc, (arguments_effect site t).pc, equal]
  have last := sized_phase_public
    (show sizedPhaseChecked 48 [] [] [call site] = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) next (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [observations_append, observations_append, first, last]

end Crypto.BlsFp2Inverse.RISCV64
