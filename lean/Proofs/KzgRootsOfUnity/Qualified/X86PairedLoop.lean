import Proofs.KzgRootsOfUnity.Qualified.X86IterationTrace
import Proofs.KzgRootsOfUnity.Qualified.X86Schedule

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)

theorem paired_loop {base : Val} {s t u v : Cpu} {order i : Nat}
    {a : ScopedInvocation base s order} {b : ScopedInvocation base t order}
    (left : LoopStart a u i) (right : LoopStart b v i)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (destination : s.regs.get .rsi = t.regs.get .rsi)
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

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
