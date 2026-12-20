import Proofs.KzgDomain.Qualified.RISCVRootPublic
import Proofs.KzgFrPow.RISCVTraceBound

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrPow.RISCV64 (epilogue restoreLoads allocation saved loadWord)

theorem blob_conversion {base : Addr} {s t u v x y : CPU} {order : Nat}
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


private theorem prep_size (base : Addr) (s : CPU) (k : Nat) (hk : k ≤ 32) :
    (preparationEvents base s k).length ≤ 200 := by
  have l (n : Nat) : (logEvents base n).length = 4*n+2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [logEvents,List.length_append,ih]; simp;omega
  simp only [preparationEvents,List.length_append,observations_length,l]
  change _ + (4*k+2) + _ + _ + _ + _ + _ ≤ _
  have f : (enter ++ logInit).length + (exponentHeadEvents base).length + (exponentReads base).length +
      (exponentShiftEvents base).length + (exponentWrites base (locals s)).length +
      (generatorCallEvents base (locals s)).length ≤ 70 := by
    change (enter ++ logInit).length + 4 + 4 + 10 + 4 + 5 ≤ 70
    decide +kernel
  rw [List.length_append] at f
  omega

theorem blob_roots {base : Addr} {s t : CPU} {order : Nat}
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
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, nConv, convA, convB⟩ := blob_conversion prepA prepB convertedA convertedB stack dest
  obtain ⟨powInput, argsA, tableA, sizeA, sameA, ⟨_, budgetA, pathA⟩, edgeA⟩ := enter_power a prepA convertedA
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
  obtain ⟨_, _, _, nLoop, loopA, loopB, endA, endB⟩ :=
    paired_loop a b initialA initialB stack dest (by decide) (by omega) fits
  have retA := finish_path a.toInvocation endA
  have retB := finish_path b.toInvocation endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm))] at retB
  refine ⟨_, _, _, ?_, (((((startA.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((startB.append convB).append edgeB).append powB).append visitB).append loopB).append retB,
    finish a.toInvocation endA, finish b.toInvocation endB⟩
  simp only [List.length_append,stepBound,initialBound,observations_length]
  have start := prep_size base s k hi
  have powSize := Crypto.Kzg.FrPow.RISCV64.serial_events_bound powInput
  have a1 : powerCall.length ≤ 10 := by decide
  have a2 : (firstEvents base (s.reg 11#5)).length ≤ 40 := by
    change 30 ≤ 40
    decide
  have a3 : exit.length ≤ 19 := by decide
  omega

#print axioms blob_conversion
#print axioms blob_roots

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
