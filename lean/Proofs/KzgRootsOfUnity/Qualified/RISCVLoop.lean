import Proofs.KzgRootsOfUnity.Qualified.RISCVIteration

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Kzg.FrPow.RISCV64 (framed)

structure LoopEnd (base : Addr) (s out : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ initialBound + 1000 * (order - 1) + 1 ∧ LinkedReplay base s events out
  pc : out.pc = base + 0xd4#64
  stack : out.reg 2#5 = locals s
  written : Prefix out.mem (s.reg 11#5) order order
  saves : ∀ p, (savedArea s).Contains p → out.mem.cells p = (framed 80 s).mem.cells p

theorem leave_loop {base : Addr} {s t : CPU} {order : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart base s t order order) (fits : order ≤ 2 ^ 32) :
    LinkedReplay base t (observations [guard] t) (afterGuard t) ∧
      LoopEnd base s (afterGuard t) order := by
  obtain ⟨_, bound, front⟩ := current.path
  have trail := fragment_replay loop_fragments.1 current.pc
    (front.keeps_code c.code) (front.keep_fetch c.root_fetch) (by exact ⟨rfl, trivial⟩)
  have pc := guard_pc current.pc current.index current.orderReg (by omega) fits
  have mem : (afterGuard t).mem = t.mem := by rw [guard_effect, Crypto.RISCV64.memory_advance]
  have stack : (afterGuard t).reg 2#5 = locals s := by
    rw [guard_effect, Crypto.RISCV64.reg_advance]
    exact current.stack
  have path : ∃ events : List (List Access), events.length ≤ initialBound + 1000 * (order - 1) + 1 ∧
      LinkedReplay base s events (afterGuard t) :=
    ⟨_, by simpa only [List.length_append, observations_length] using Nat.add_le_add_right bound 1, front.append trail⟩
  refine ⟨trail, path, by simpa using pc, stack, ?_, ?_⟩
  · rw [mem]
    exact current.written
  · intro p hit
    rw [mem]
    exact current.saves p hit

theorem run_loop {base : Addr} {s t : CPU} {order i : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart base s t order i) (positive : 0 < i) (within : i ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ out, LoopEnd base s out order := by
  have descend (remaining : Nat) : ∀ {u : CPU} {j : Nat}, order - j = remaining →
      LoopStart base s u order j → 0 < j → j ≤ order → ∃ out, LoopEnd base s out order := by
    induction remaining with
    | zero =>
      intro u j left data _ bound
      have done : j = order := by omega
      subst j
      exact ⟨_, (leave_loop c data fits).2⟩
    | succ n ih =>
      intro u j left data active bound
      have more : j < order := by omega
      have step := iterate c data active more fits
      exact ih (by omega : order - (j + 1) = n) step.next (by omega) (by omega)
  exact descend _ rfl current positive within

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
