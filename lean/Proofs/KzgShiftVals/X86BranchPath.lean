import Proofs.KzgShiftVals.X86LoopState

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)

theorem branch_target {base : Val} (c : Invocation base) : canonical (base + 0xae#64) = true :=
  (c.code.code 0xae (by decide +kernel)).1

theorem test_target {base : Val} (c : Invocation base) : canonical (base + 0x43#64) = true :=
  (c.code.code 0x43 (by decide +kernel)).1

theorem branch_fields {base : Val} {c : Invocation base} {s : Cpu} {i : Nat} (state : LoopAt c s i) :
    (tested s).rip = base + (if i < c.n then 0x48#64 else 0xae#64) ∧
    (tested s).regs = s.regs ∧ (tested s).mem = s.mem ∧ (tested s).ms = none := by
  have address : s.rip + 107#64 = base + 0xae#64 := by rw [state.pc, BitVec.add_assoc]; rfl
  exact ⟨test_pc state.pc state.live state.index state.count state.range (count_fits c.valuesValid) (branch_target c),
    (test_effect s state.live (address.symm ▸ branch_target c)).2⟩

theorem branch_path {base : Val} {c : Invocation base} {s : Cpu} {i : Nat} (state : LoopAt c s i) :
    LinkedReplay base c.authority s (wrapperEvents testIndex s) (tested s) := by
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  apply wrapper_fragment (ops := testIndex) (off := 0x43) (by decide +kernel) state.wrapper rights state.pc
    (branch_fields state).2.2.2
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem latch_path {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + 0xa8#64) (live : s.ms = none) (image : loaded x86Instructions base s) :
    LinkedReplay base c.authority s (wrapperEvents nextIndex s) (advanced s) := by
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  apply wrapper_fragment (ops := nextIndex) (off := 0xa8) (by decide +kernel) image rights pc
    (advance_effect pc live (test_target c)).2.2.2
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

end Crypto.Kzg.ShiftVals.X86_64
