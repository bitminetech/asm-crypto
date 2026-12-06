import Proofs.KzgShiftVals.RISCVNext

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

theorem loop_serial {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (reach : LoopAt c s i) :
    ∃ stop trace, Path base s trace stop ∧ LoopAt c stop c.n := by
  have bounded := reach.range
  have count : i + (c.n - i) = c.n := by omega
  generalize h : c.n - i = iterations at count
  clear h bounded
  induction iterations generalizing i s with
  | zero =>
    have last : i = c.n := by omega
    subst i
    exact ⟨s, [], .nil s, reach⟩
  | succ iterations ih =>
    obtain ⟨now, next⟩ := next_iteration reach (by omega)
    obtain ⟨stop, later, rest, output⟩ := ih next (by omega)
    exact ⟨stop, iterationTrace s ++ later, now.append rest, output⟩

end Crypto.Kzg.ShiftVals.RISCV64
