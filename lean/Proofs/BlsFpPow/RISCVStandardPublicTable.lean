import Proofs.BlsFpPow.RISCVStandardTableIteration
import Proofs.BlsFpPow.RISCVStandardPublicProduct

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied)

open Crypto.RISCV64 (Addr CPU)

set_option maxRecDepth 17000 in
theorem table_step_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b)
    {s t : CPU} (j : Fin 16) (minimum : 2 ≤ j.val)
    (left : TableAt a s j.val) (right : TableAt b t j.val) (imagesS : Images base s) (imagesT : Images base t) :
    Native base s (tableStepEvents base s) (tableStep base s) ∧
      Native base t (tableStepEvents base s) (tableStep base t) ∧
      TableAt a (tableStep base s) (j.val + 1) ∧ TableAt b (tableStep base t) (j.val + 1) := by
  obtain ⟨stepS, resultS, argsS, pcS, retS⟩ := table_iteration_exact a j minimum left imagesS
  obtain ⟨stepT, resultT, argsT, pcT, retT⟩ := table_iteration_exact b j minimum right imagesT
  have front := (fetch_linear_public tableArgs (left.pc.trans right.pc.symm) table_args_linear).1
  have middle := call_public pub 0 argsS argsT pcS pcT
  have after := fetch_last_public tableAdvance tableJump (retS.trans retT.symm) table_advance_linear table_jump_fetch
  have trace : tableStepEvents base s = tableStepEvents base t := by
    simp only [tableStepEvents]
    have latch : observations tableLatch (childOutput base 0 (execute tableArgs s)) =
        observations tableLatch (childOutput base 0 (execute tableArgs t)) := after
    rw [front, middle, latch]
  exact ⟨stepS, trace.symm ▸ stepT, resultS, resultT⟩

def tableSteps (base : Addr) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => tableStep base (tableSteps base s n)

set_option maxRecDepth 16000 in
theorem table_loop_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (left : TableAt a s 2) (right : TableAt b t 2)
    (imagesS : Images base s) (imagesT : Images base t) (n : Nat) (fits : n ≤ 14) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8) ∧
      Native base s events (tableSteps base s n) ∧ Native base t events (tableSteps base t n) ∧
      TableAt a (tableSteps base s n) (2 + n) ∧ TableAt b (tableSteps base t n) (2 + n) := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, .done _, left, right⟩
  | succ n ih =>
    obtain ⟨_, count, first, second, atS, atT⟩ := ih (by omega)
    let j : Fin 16 := ⟨2 + n, by omega⟩
    obtain ⟨lastS, lastT, readyS, readyT⟩ := table_step_public pub j (by change 2 ≤ 2 + n; omega) atS atT
      (first.keep_images imagesS) (second.keep_images imagesT)
    refine ⟨_, ?_, first.append lastS, second.append lastT, readyS, readyT⟩
    rw [List.length_append, count, table_step_count, Nat.succ_mul]

end Crypto.BlsFpPow.RISCV64.Standard
