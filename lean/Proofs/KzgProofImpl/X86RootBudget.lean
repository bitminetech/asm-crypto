import Proofs.KzgRootsOfUnity.Qualified.X86Paired

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrPow.X86_64 (status_effect status_facts statusZero cleared)
open Crypto.Kzg.FrPow (ExponentWords)

set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

private theorem bounded_loop {base : Val} {s t u v : Cpu} {order i : Nat}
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
      rw [public_length,Nat.sub_self];exact Nat.le_refl 2
    | succ n ih =>
      intro u v i distance us vs positive below
      have more : i < order := by omega
      obtain ⟨_, nextA, traceA⟩ := iterate_segment a us positive more fits
      obtain ⟨_, nextB, traceB⟩ := iterate_segment b vs positive more fits
      have same := iteration_events_public us vs traceA traceB stack destination more fits
      have pathB := traceB.path
      rw [← same] at pathB
      obtain ⟨x, y, _, budget, tailA, tailB, endA, endB⟩ := ih (by omega : order - (i + 1) = n)
        nextA nextB (by omega) (by omega)
      refine ⟨x, y, _, ?_, traceA.path.append tailA, pathB.append tailB, endA, endB⟩
      rw [List.length_append]
      have := traceA.bound
      omega
  exact walk _ rfl left right positive within

private theorem bounded_pair {base : Val} {s t u v x y : Cpu} {order : Nat}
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

private theorem domain_finish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents exit s = publicEvents exit t := by
  rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
  have fs := status_facts s ls
  have ft := status_facts t lt
  have nextPC : (cleared s).rip = (cleared t).rip := by
    rw [status_effect _ ls, status_effect _ lt]
    change s.rip + 2#64 = t.rip + 2#64
    rw [pc]
  have sameSP := fs.2.1.trans (sp.trans ft.2.1.symm)
  have tail := Crypto.Kzg.FrPow.X86_64.return_public 72#64 fs.1 ft.1 nextPC sameSP
  change (s.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared s) =
    (t.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared t)
  rw [pc, tail]

theorem bounded_roots {base : Val} {s t : Cpu} {order : Nat}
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
  obtain ⟨readyA, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, costConv, convA, convB⟩ := bounded_pair prepA prepB convertedA convertedB stack dest
  obtain ⟨powEntry, argsA, linkA, tableA, sizeA, wordsA, childMemA, ⟨_, budgetA, pathA⟩, edgeA⟩ :=
    enter_power a prepA convertedA
  obtain ⟨_, argsB, linkB, tableB, sizeB, wordsB, childMemB, ⟨_, budgetB, pathB⟩, edgeB⟩ :=
    enter_power b prepB convertedB
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)
    (convertedA.sp.trans (localSP.trans convertedB.sp.symm)) convertedA.live convertedB.live] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB linkA linkB wordsA wordsB stack dest
  obtain ⟨afterA, valueA⟩ := run_power a pathA argsA linkA tableA sizeA wordsA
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
  obtain ⟨doneA, _, _, costLoop, loopA, loopB, endA, endB⟩ :=
    bounded_loop initialA initialB stack dest (by decide) (by omega) fits
  obtain ⟨_, factsA, retA⟩ := finish_segment a endA
  obtain ⟨_, factsB, retB⟩ := finish_segment b endB
  rw [← domain_finish_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm)) endA.live endB.live] at retB
  refine ⟨_, _, _, ?_, (((((prepA.canonicalTrace.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((prepStepB.append convB).append edgeB).append powB).append visitB).append loopB).append retB, factsA, factsB⟩

  have start : (preparationEvents s).length ≤ 100 := by
    simp only [preparationEvents,List.length_append,public_length]
    decide
  have edge : (publicEvents powerCall readyA).length ≤ 10 := by rw [public_length];decide
  have power := Crypto.Kzg.FrPow.X86_64.serial_bound powEntry
  have first : (publicEvents firstWord afterA).length ≤ 20 := by rw [public_length];decide
  have last : (publicEvents exit doneA).length ≤ 18 := by rw [public_length];decide
  simp only [List.length_append,stepBound,initialBound]
  omega

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
