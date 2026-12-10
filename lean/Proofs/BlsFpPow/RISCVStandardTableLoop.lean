import Proofs.BlsFpPow.RISCVStandardTableIteration

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.RISCV64 (Addr CPU)

set_option maxRecDepth 16000 in
theorem table_loop {base : Addr} (c : Invocation base) (s : CPU) (steps : Nat) (fits : steps ≤ 14)
    (initial : TableAt c s 2) (images : Images base s) :
    ∃ out events, events.length = steps * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8) ∧
      Native base s events out ∧ TableAt c out (2 + steps) := by
  induction steps with
  | zero => exact ⟨s, [], rfl, .done _, initial⟩
  | succ n ih =>
    obtain ⟨middle, _, beforeCount, before, ready⟩ := ih (by omega)
    let j : Fin 16 := ⟨2 + n, by omega⟩
    obtain ⟨out, _, afterCount, after, result⟩ := table_iteration c j (by change 2 ≤ 2 + n; omega)
      ready (before.keep_images images)
    refine ⟨out, _, ?_, before.append after, result⟩
    rw [List.length_append, beforeCount, afterCount, Nat.succ_mul]

theorem build_table {base : Addr} (c : Invocation base) :
    ∃ out events, events.length = 98 + 14 * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8) ∧
      Native base c.cpu events out ∧ TableAt c out 16 := by
  obtain ⟨start, _, frontCount, front, ready⟩ := table_start c
  obtain ⟨out, _, tableCount, loop, complete⟩ := table_loop c start 14 (by decide) ready
    (c.images.wrapper_run front)
  refine ⟨out, _, ?_, (Native.ofWrapper front).append loop, complete⟩
  rw [List.length_append, frontCount, tableCount]

end Crypto.BlsFpPow.RISCV64.Standard
