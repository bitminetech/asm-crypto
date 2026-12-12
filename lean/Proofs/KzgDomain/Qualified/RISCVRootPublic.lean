import Proofs.KzgRootsOfUnity.Qualified.RISCVPaired

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU)

theorem paired_with_results {base : Addr} {s t : CPU} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ u v events, LinkedReplay base s events u ∧ LinkedReplay base t events v ∧
      Returned base s u order ∧ Returned base t v order := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have localSP : locals s = locals t := congrArg (· - 192#64) stack
  obtain ⟨_, prepA, startA⟩ := prepare_exponent a lo hi
  obtain ⟨_, prepB, startB⟩ := prepare_exponent b lo hi
  have prepared : preparationEvents base s k = preparationEvents base t k := by
    unfold preparationEvents
    rw [entry_events_public (a.pc.trans b.pc.symm) stack input, localSP]
  rw [← prepared] at startB
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, convA, convB⟩ := conversion_paired prepA prepB convertedA convertedB stack dest
  obtain ⟨_, argsA, tableA, sizeA, sameA, ⟨_, budgetA, pathA⟩, edgeA⟩ := enter_power a prepA convertedA
  obtain ⟨_, argsB, tableB, sizeB, sameB, ⟨_, budgetB, pathB⟩, edgeB⟩ := enter_power b prepB convertedB
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB stack dest
  obtain ⟨_, powerA⟩ := run_power a pathA argsA tableA sizeA
  obtain ⟨_, powerB⟩ := run_power b pathB argsB tableB sizeB
  have powA := powerA.canonicalTrace
  have powB := powerB.canonicalTrace
  rw [← roots] at powB
  obtain ⟨_, pA, runA⟩ := powerA.trace
  obtain ⟨_, pB, runB⟩ := powerB.trace
  obtain ⟨_, firstA, visitA⟩ := first_value_segment a (by rw [List.length_append]; omega) (pathA.append runA) powerA two
  obtain ⟨_, firstB, visitB⟩ := first_value_segment b (by rw [List.length_append]; omega) (pathB.append runB) powerB two
  rw [← dest] at visitB
  have initialA := firstA.loop_start (first_saved a two prepA convertedA powerA firstA sameA)
  have initialB := firstB.loop_start (first_saved b two prepB convertedB powerB firstB sameB)
  obtain ⟨_, _, _, _, loopA, loopB, endA, endB⟩ :=
    paired_loop a b initialA initialB stack dest (by decide) (by omega) fits
  have retA := finish_path a.toInvocation endA
  have retB := finish_path b.toInvocation endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm))] at retB
  exact ⟨_, _, _, (((((startA.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((startB.append convB).append edgeB).append powB).append visitB).append loopB).append retB,
    finish a.toInvocation endA, finish b.toInvocation endB⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
