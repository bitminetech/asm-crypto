import Proofs.AES128CTR.RISCV64MixLeafReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def mixSelectorLoad : Op := .core (Crypto.Poly1305.RISCV64.scalar (.load .double 12 12 0) 2)

def mixSelector (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 12#5)

def mixSelected (s : CPU) : CPU := (s.advance 2).put 12#5 (mixSelector s)

theorem mix_selector_bound : checkFragment .mix 0 [mixSelectorLoad] = true := by decide +kernel

theorem mix_selector_effect (s : CPU) :
    runDecoded [mixSelectorLoad] s = mixSelected s := by
  change (s.advance 2).put 12 (s.mem.read64 (s.reg 12 + 0#64)) = _
  rw [BitVec.add_zero]
  rfl

theorem mix_selected_mode (s : CPU) : mixColumnsEnabled (mixSelected s) = (mixSelector s != 0#64) := by
  unfold mixColumnsEnabled mixSelected
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem mix_selected_reg (s : CPU) (r : Reg) (different : r ≠ 12#5) :
    (mixSelected s).reg r = s.reg r := by
  unfold mixSelected
  rw [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  by_cases zero : r = 0#5
  · subst r; rfl
  · simp [zero, different]

def executeMixCall (s : CPU) : CPU := executeMix (mixSelected s)

def mixCallEvents (s : CPU) : List (List Access) :=
  observations [mixSelectorLoad] s ++ mixEvents (mixSelected s)

theorem mix_call_observed (base : BitVec 64) (s : CPU)
    (pc : s.pc = CtrRoutine.mix.address base)
    (read : (Access.read (s.reg 12#5) .double).permitted s.mem = true)
    (access : MixLeafAccess (mixSelected s)) (perms : MixPermissions (mixSelected s))
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixCallEvents s) (executeMixCall s) ∧ (mixCallEvents s).length ≤ 532 := by
  have grants : DataGrants [mixSelectorLoad] s := by
    constructor
    · change (Access.read (s.reg 12#5 + 0#64) .double).permitted s.mem && true = true
      simpa only [BitVec.add_zero, Bool.and_true, decide_true] using read
    · trivial
  have front := fragment_observed mix_selector_bound (pc.trans (BitVec.add_zero _).symm) code entry grants
  rw [mix_selector_effect] at front
  have next : (mixSelected s).pc = CtrRoutine.mix.address base + 2#64 := congrArg (· + 2#64) pc
  obtain ⟨body, bound⟩ := mix_leaf_observed base (mixSelected s) next access perms (front.keeps_code code)
    (front.keeps_exec entry)
  refine ⟨front.append body, ?_⟩
  simp only [mixCallEvents, List.length_append, observations_length, List.length_singleton]
  omega

theorem mix_call_public_trace {s t : CPU} (same : PublicFlow mixPublicRegisters s t)
    (selector : mixSelector s = mixSelector t) : mixCallEvents s = mixCallEvents t := by
  have pointer := same.regs 12#5 (by decide)
  have front : observations [mixSelectorLoad] s = observations [mixSelectorLoad] t := by
    change [[Access.fetch s.pc 2, Access.read (s.reg 12#5 + 0#64) .double]] =
      [[Access.fetch t.pc 2, Access.read (t.reg 12#5 + 0#64) .double]]
    rw [same.pc, pointer]
  have after : PublicFlow mixPublicRegisters (mixSelected s) (mixSelected t) := by
    refine ⟨congrArg (· + 2#64) same.pc, ?_⟩
    intro r member
    by_cases chosen : r = 12#5
    · subst r
      simpa [mixSelected, Crypto.RISCV64.reg_put] using selector
    · rw [mix_selected_reg _ _ chosen, mix_selected_reg _ _ chosen]
      exact same.regs _ member
  exact congrArg₂ List.append front (mix_leaf_public_trace after)

end Crypto.AES128CTR.RISCV64
