import Proofs.KzgRootsOfUnity.Qualified.RISCVLoopTrace
import Proofs.KzgRootsOfUnity.Qualified.RISCVLoop

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

theorem paired_loop {base : Addr} {s t u v : CPU} {order i : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (left : LoopStart base s u order i) (right : LoopStart base t v order i)
    (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 11#5 = t.reg 11#5)
    (positive : 0 < i) (within : i ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ x y events, events.length ≤ 1000 * (order - i) + 1 ∧ LinkedReplay base u events x ∧ LinkedReplay base v events y ∧
      LoopEnd base s x order ∧ LoopEnd base t y order := by
  have descend (remaining : Nat) :
      ∀ {u v : CPU} {i : Nat}, order - i = remaining →
        LoopStart base s u order i → LoopStart base t v order i → 0 < i → i ≤ order →
        ∃ x y events, events.length ≤ 1000 * (order - i) + 1 ∧ LinkedReplay base u events x ∧ LinkedReplay base v events y ∧
          LoopEnd base s x order ∧ LoopEnd base t y order := by
    induction remaining with
    | zero =>
      intro u v i distance ju jv _ below
      have same : i = order := by omega
      subst i
      obtain ⟨testA, endA⟩ := leave_loop a ju fits
      obtain ⟨testB, endB⟩ := leave_loop b jv fits
      rw [← guard_public (ju.pc.trans jv.pc.symm)] at testB
      exact ⟨_, _, _, by simp [observations_length], testA, testB, endA, endB⟩
    | succ n ih =>
      intro u v i distance ju jv index below
      have more : i < order := by omega
      have one := iterate a ju index more fits
      have two := iterate b jv index more fits
      have trace := iteration_events_public a b ju jv stack table index more fits
      have path := two.path
      rw [← trace] at path
      obtain ⟨x, y, events, len, tailA, tailB, endA, endB⟩ :=
        ih (by omega : order - (i + 1) = n) one.next two.next (by omega) (by omega)
      refine ⟨x, y, _, ?_, one.path.append tailA, path.append tailB, endA, endB⟩
      rw [List.length_append]
      have h := one.bound
      omega
  exact descend _ rfl left right positive within

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
