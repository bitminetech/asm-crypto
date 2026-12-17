import Proofs.KzgRootsOfUnity.Qualified.RISCVPaired

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU)

set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

open Crypto.RISCV64 (Access)
private theorem count_log (base : Addr) (k : Nat) : (logEvents base k).length = 4*k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logEvents,List.length_append,ih]
    simp only [List.length_cons,List.length_nil];omega

private theorem bounded_pair {base : Addr} {s t u v x y : CPU} {order : Nat}
    (pa : Prepared base s u order) (pb : Prepared base t v order)
    (a : Converted base s u x) (b : Converted base t v y)
    (stack : s.reg 2#5 = t.reg 2#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ events, events.length ≤ Crypto.Kzg.FrFromU64.RISCV64.stepBound ∧ LinkedReplay base u events x ∧ LinkedReplay base v events y := by
  obtain ⟨left, m, n, o, rfl, lp, lr⟩ := a.nativeTrace
  obtain ⟨right, i, j, k, rfl, rp, rr⟩ := b.nativeTrace
  have localSP : locals s = locals t := congrArg (· - 192#64) stack
  have same : Crypto.Kzg.FrFromU64.RISCV64.SamePublic left right :=
    ⟨pa.stack.trans (localSP.trans pb.stack.symm), pa.dest.trans (dest.trans pb.dest.symm),
      pa.source.trans ((congrArg (· + 64#64) localSP).trans pb.source.symm), pa.link.trans pb.link.symm⟩
  rw [← Crypto.Kzg.FrFromU64.RISCV64.same_trace same lp rp] at rr
  refine ⟨_, ?_, lr, rr⟩
  simp only [List.length_append, lp.wrapper.event_count, lp.inner.event_count, lp.tail.event_count,
    Crypto.Kzg.FrFromU64.RISCV64.stepBound, Nat.le_refl]

theorem bounded_roots {base : Addr} {s t : CPU} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ u v events, events.length ≤ stepBound order ∧ LinkedReplay base s events u ∧ LinkedReplay base t events v ∧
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
  obtain ⟨readyA, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, costConv, convA, convB⟩ := bounded_pair prepA prepB convertedA convertedB stack dest
  obtain ⟨powEntry, argsA, tableA, sizeA, sameA, ⟨_, budgetA, pathA⟩, edgeA⟩ := enter_power a prepA convertedA
  obtain ⟨_, argsB, tableB, sizeB, sameB, ⟨_, budgetB, pathB⟩, edgeB⟩ := enter_power b prepB convertedB
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB stack dest
  obtain ⟨afterA, powerA⟩ := run_power a pathA argsA tableA sizeA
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
  obtain ⟨doneA, _, _, costLoop, loopA, loopB, endA, endB⟩ :=
    paired_loop a b initialA initialB stack dest (by decide) (by omega) fits
  have retA := finish_path a.toInvocation endA
  have retB := finish_path b.toInvocation endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm))] at retB
  refine ⟨_, _, _, ?_, (((((startA.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((startB.append convB).append edgeB).append powB).append visitB).append loopB).append retB,
    finish a.toInvocation endA, finish b.toInvocation endB⟩

  have start : (preparationEvents base s k).length ≤ 200 := by
    simp only [preparationEvents,List.length_append,observations_length,count_log]
    have z : (exponentHeadEvents base).length = 4 ∧ (exponentReads base).length = 4 ∧
        (exponentShiftEvents base).length = 10 ∧ (exponentWrites base (locals s)).length = 4 ∧
        (generatorCallEvents base (locals s)).length ≤ 10 := by
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      change 5 ≤ 10;decide
    have w : enter.length + logInit.length ≤ 35 := by decide
    omega
  have edge : (observations powerCall readyA).length ≤ 10 := by rw [observations_length];decide
  have power := Crypto.Kzg.FrPow.RISCV64.serial_events_bound powEntry
  have first : (firstEvents base (s.reg 11#5)).length = 30 := rfl
  have last : (observations exit doneA).length ≤ 19 := by rw [observations_length];decide
  simp only [List.length_append,stepBound,initialBound]
  omega

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
