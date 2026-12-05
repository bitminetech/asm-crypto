import Proofs.KzgRootsOfUnity.X86IterationTrace
import Proofs.KzgRootsOfUnity.X86Schedule

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)

theorem paired_loop {base : Val} {s t u v : Cpu} {order i : Nat}
    {a : Invocation base s order} {b : Invocation base t order}
    (left : LoopStart a u i) (right : LoopStart b v i)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (destination : s.regs.get .rdi = t.regs.get .rdi)
    (positive : 0 < i) (within : i ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ x y events, LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y ∧
      LoopEnd a x ∧ LoopEnd b y := by
  have walk (remaining : Nat) : ∀ {u v : Cpu} {i : Nat}, order - i = remaining →
      LoopStart a u i → LoopStart b v i → 0 < i → i ≤ order →
      ∃ x y events, LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y ∧
        LoopEnd a x ∧ LoopEnd b y := by
    induction remaining with
    | zero =>
      intro u v i distance us vs _ below
      have done : i = order := by omega
      subst i
      obtain ⟨lastA, branchA⟩ := leave_loop_segment a us fits
      obtain ⟨lastB, branchB⟩ := leave_loop_segment b vs fits
      rw [← test_events_public (us.pc.trans vs.pc.symm) us.live vs.live] at branchB
      exact ⟨_, _, _, branchA, branchB, lastA, lastB⟩
    | succ n ih =>
      intro u v i distance us vs positive below
      have more : i < order := by omega
      obtain ⟨_, nextA, traceA⟩ := iterate_segment a us positive more fits
      obtain ⟨_, nextB, traceB⟩ := iterate_segment b vs positive more fits
      have same := iteration_events_public us vs traceA traceB stack destination more fits
      have pathB := traceB.path
      rw [← same] at pathB
      obtain ⟨x, y, _, tailA, tailB, endA, endB⟩ := ih (by omega : order - (i + 1) = n)
        nextA nextB (by omega) (by omega)
      exact ⟨x, y, _, traceA.path.append tailA, pathB.append tailB, endA, endB⟩
  exact walk _ rfl left right positive within

theorem paired_replay {base : Val} {s t : Cpu} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (destination : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ u v events, LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨_, setupA, traceA⟩ := setup_with_trace a lo hi
  obtain ⟨_, setupB, traceB⟩ := setup_with_trace b lo hi
  obtain ⟨_, headA, headB⟩ := setup_paired traceA traceB stack
  obtain ⟨_, valueA, powerA⟩ := root_value_segment a setupA
  obtain ⟨_, valueB, powerB⟩ := root_value_segment b setupB
  obtain ⟨_, rootA, rootB⟩ := power_paired setupA setupB powerA powerB stack
  obtain ⟨_, initialA, firstA⟩ := first_value_segment a valueA two
  obtain ⟨_, initialB, firstB⟩ := first_value_segment b valueB two
  have table := valueA.table.trans (destination.trans valueB.table.symm)
  rw [← first_events_public valueA.pc valueB.pc valueA.live valueB.live table] at firstB
  obtain ⟨finalA, finalB, _, loopA, loopB, endA, endB⟩ :=
    paired_loop initialA.loop_start initialB.loop_start stack destination (by decide) (by omega) fits
  obtain ⟨_, _, retA⟩ := finish_segment a endA
  obtain ⟨_, _, retB⟩ := finish_segment b endB
  have size := endA.stack.trans ((congrArg (· - 120#64) stack).trans endB.stack.symm)
  have returned : publicEvents exit finalA = publicEvents exit finalB := by
    rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
    exact Crypto.Kzg.FrInverse.X86_64.return_public 72#64 endA.live endB.live (endA.pc.trans endB.pc.symm) size
  rw [← returned] at retB
  exact ⟨_, _, _, (((headA.append rootA).append firstA).append loopA).append retA,
    (((headB.append rootB).append firstB).append loopB).append retB⟩

theorem schedule_replay {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (env : Environment c) {events : List Event} (path : LinkedReplay base c.authority s events t) :
    ∃ out, LinkedSchedule base c.authority env 0 s events out ∧
      ∀ e ∈ events, CallAccess (scope base s order) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, actual, _⟩ :=
    path.scheduled env c.permissions c.wrapper_held c.multiply_held 0 s.mem (KeepsBorrowed.refl _ _)
  have entry : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have scheduled : LinkedSchedule base c.authority env 0 s events {t with mem := m} :=
    Eq.mp (congrArg (fun x : Cpu => LinkedSchedule base c.authority env 0 x events {t with mem := m}) entry) actual
  exact ⟨_, scheduled, path.borrowed_accesses c.permissions⟩

end Crypto.Kzg.RootsOfUnity.X86_64
