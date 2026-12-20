import Proofs.KzgDomain.Qualified.X86RootPublic
import Proofs.KzgFrPow.X86TraceBound

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrPow.X86_64 (status_effect status_facts statusZero cleared)
open Crypto.Kzg.FrPow (ExponentWords)

theorem blob_conversion {base : Val} {s t u v x y : Cpu} {order : Nat}
    {a : ScopedInvocation base s order} {b : ScopedInvocation base t order}
    (p : Prepared a u) (q : Prepared b v)
    (c : Converted base a.authority s u x) (d : Converted base b.authority t v y)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events, events.length ≤ Crypto.Kzg.FrFromU64.X86_64.stepBound ∧ LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y := by
  obtain ⟨left, m, n, o, rfl, lp, lr⟩ := c.nativeTrace
  obtain ⟨right, i, j, k, rfl, rp, rr⟩ := d.nativeTrace
  have sp := p.arguments.stack.trans ((congrArg (fun p => p - 120#64 - 8#64) stack).trans q.arguments.stack.symm)
  have same : Crypto.Kzg.FrFromU64.X86_64.SamePublic left right :=
    ⟨sp, p.arguments.output.trans (dest.trans q.arguments.output.symm),
      p.arguments.input.trans q.arguments.input.symm, p.arguments.link.trans q.arguments.link.symm⟩
  rw [← Crypto.Kzg.FrFromU64.X86_64.public_trace same lp rp] at rr
  refine ⟨_, ?_, lr, rr⟩
  simp [Crypto.Kzg.FrFromU64.X86_64.edgeEvents, Crypto.Kzg.FrFromU64.X86_64.stepBound,
    lp.entry.event_count, lp.child.event_count, lp.tail.event_count,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


theorem blob_loop {base : Val} {s t u v : Cpu} {order i : Nat}
    {a : ScopedInvocation base s order} {b : ScopedInvocation base t order}
    (left : LoopStart a u i) (right : LoopStart b v i)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (destination : s.regs.get .rsi = t.regs.get .rsi)
    (positive : 0 < i) (within : i ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ x y events, events.length ≤ 1000 * (order - i) + 2 ∧ LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y ∧
      LoopEnd a x ∧ LoopEnd b y := by
  have walk (remaining : Nat) : ∀ {u v : Cpu} {i : Nat}, order - i = remaining →
      LoopStart a u i → LoopStart b v i → 0 < i → i ≤ order →
      ∃ x y events, events.length ≤ 1000 * (order - i) + 2 ∧ LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y ∧
        LoopEnd a x ∧ LoopEnd b y := by
    induction remaining with
    | zero =>
      intro u v i distance us vs _ below
      have done : i = order := by omega
      subst i
      obtain ⟨lastA, branchA⟩ := leave_loop_segment a us fits
      obtain ⟨lastB, branchB⟩ := leave_loop_segment b vs fits
      rw [← test_events_public (us.pc.trans vs.pc.symm) us.live vs.live] at branchB
      refine ⟨_, _, _, ?_, branchA, branchB, lastA, lastB⟩
      rw [public_length,Nat.sub_self]
      exact Nat.le_refl _
    | succ n ih =>
      intro u v i distance us vs positive below
      have more : i < order := by omega
      obtain ⟨_, nextA, traceA⟩ := iterate_segment a us positive more fits
      obtain ⟨_, nextB, traceB⟩ := iterate_segment b vs positive more fits
      have same := iteration_events_public us vs traceA traceB stack destination more fits
      have pathB := traceB.path
      rw [← same] at pathB
      obtain ⟨x, y, _, nTail, tailA, tailB, endA, endB⟩ := ih (by omega : order - (i + 1) = n)
        nextA nextB (by omega) (by omega)
      refine ⟨x, y, _, ?_, traceA.path.append tailA, pathB.append tailB, endA, endB⟩
      rw [List.length_append]
      have h := traceA.bound
      omega
  exact walk _ rfl left right positive within

open private domain_finish_public from Proofs.KzgDomain.Qualified.X86RootPublic

private theorem prep_size (s : Cpu) : (preparationEvents s).length ≤ 100 := by
  simp only [preparationEvents,List.length_append,public_length]
  decide +kernel

theorem blob_roots {base : Val} {s t : Cpu} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ u v events, events.length ≤ stepBound order ∧ LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v ∧
      Returned a u ∧ Returned b v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨_, prepA⟩ := prepare_exponent a lo hi
  obtain ⟨_, prepB⟩ := prepare_exponent b lo hi
  have prepStepB := prepB.canonicalTrace
  rw [← preparation_public a b lo hi stack input] at prepStepB
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, nConv, convA, convB⟩ := blob_conversion prepA prepB convertedA convertedB stack dest
  obtain ⟨powInput, argsA, linkA, tableA, sizeA, wordsA, childMemA, ⟨_, budgetA, pathA⟩, edgeA⟩ :=
    enter_power a prepA convertedA
  obtain ⟨_, argsB, linkB, tableB, sizeB, wordsB, childMemB, ⟨_, budgetB, pathB⟩, edgeB⟩ :=
    enter_power b prepB convertedB
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)
    (convertedA.sp.trans (localSP.trans convertedB.sp.symm)) convertedA.live convertedB.live] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB linkA linkB wordsA wordsB stack dest
  obtain ⟨_, valueA⟩ := run_power a pathA argsA linkA tableA sizeA wordsA
  obtain ⟨_, valueB⟩ := run_power b pathB argsB linkB tableB sizeB wordsB
  have powA := valueA.canonicalTrace
  have powB := valueB.canonicalTrace
  obtain ⟨_, pA, runA⟩ := valueA.trace
  obtain ⟨_, pB, runB⟩ := valueB.trace
  obtain ⟨_, firstA, visitA⟩ := first_value_segment a (by rw [List.length_append]; omega) (pathA.append runA) valueA two
  obtain ⟨_, firstB, visitB⟩ := first_value_segment b (by rw [List.length_append]; omega) (pathB.append runB) valueB two
  rw [← roots] at powB
  have table := valueA.table.trans (dest.trans valueB.table.symm)
  rw [← first_events_public valueA.pc valueB.pc valueA.live valueB.live table] at visitB
  have initialA := firstA.loop_start (first_saved a two prepA convertedA valueA firstA childMemA)
  have initialB := firstB.loop_start (first_saved b two prepB convertedB valueB firstB childMemB)
  obtain ⟨_, _, _, nLoop, loopA, loopB, endA, endB⟩ :=
    blob_loop initialA initialB stack dest (by decide) (by omega) fits
  obtain ⟨_, factsA, retA⟩ := finish_segment a endA
  obtain ⟨_, factsB, retB⟩ := finish_segment b endB
  rw [← domain_finish_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm)) endA.live endB.live] at retB
  refine ⟨_, _, _, ?_, (((((prepA.canonicalTrace.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((prepStepB.append convB).append edgeB).append powB).append visitB).append loopB).append retB, factsA, factsB⟩
  simp only [List.length_append,stepBound,initialBound,public_length]
  have start := prep_size s
  have powSize := Crypto.Kzg.FrPow.X86_64.serial_bound powInput
  have a1 : powerCall.length ≤ 10 := by decide
  have a2 : firstWord.length ≤ 20 := by decide
  have a3 : exit.length ≤ 18 := by decide
  omega

#print axioms blob_conversion
#print axioms blob_loop
#print axioms blob_roots

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
