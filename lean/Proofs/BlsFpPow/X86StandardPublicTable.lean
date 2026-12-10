import Proofs.BlsFpPow.X86StandardPublicControl
import Proofs.BlsFpPow.X86StandardPublicProduct

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.BlsFpPow.X86_64 (tableLatch table_latch_public)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem table_args_pc {base : Val} {c : Invocation false base} {s : Cpu} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val) : (execute tableArgs s).rip = callAddress base 0 := by
  have start : s.rip = base + BitVec.ofNat 64 187 := by simpa only [if_pos i.isLt] using current.pc
  have setup := prepare_table s i.val (by omega) current.frame.active current.cursor
  rw [setup.pc, start, BitVec.add_assoc]
  rfl

private theorem table_step_count (base : Val) (s : Cpu) :
    (tableStepEvents base s).length = Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 8 := by
  simp only [tableStepEvents, List.length_append, observation_count, product_count]
  have setup : tableArgs.length = 3 := rfl
  have latch : tableLatch.length = 4 := rfl
  omega

set_option maxRecDepth 15000 in
theorem table_step_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (i : Fin 16) (starts : 2 ≤ i.val) (left : TableAt a s i.val) (right : TableAt b t i.val)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    Native false base a.authority s (tableStepEvents base s) (tableStep s base) ∧
      Native false base b.authority t (tableStepEvents base s) (tableStep t base) ∧
      TableAt a (tableStep s base) (i.val + 1) ∧ TableAt b (tableStep t base) (i.val + 1) := by
  obtain ⟨first, nextS, inputsS, retS⟩ := table_step_exact a i starts left codeS childS
  obtain ⟨second, nextT, inputsT, retT⟩ := table_step_exact b i starts right codeT childT
  have argsS := prepare_operands a i starts left
  have argsT := prepare_operands b i starts right
  have prep := table_args_public (left.pc.trans right.pc.symm) argsS.active argsT.active
  have product := product_public 0 same argsS argsT (table_args_pc i starts left) (table_args_pc i starts right) inputsS inputsT
  have latch := table_latch_public (retS.trans retT.symm) nextS.frame.active nextT.frame.active
  have equal : tableStepEvents base s = tableStepEvents base t := by
    simp only [tableStepEvents]
    rw [prep, product, latch]
  exact ⟨first, equal.symm ▸ second, nextS, nextT⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem table_run_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (left : TableAt a s 2) (right : TableAt b t 2) (n : Nat) (fits : n ≤ 14)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 8) ∧
      Native false base a.authority s events (precompute s base n) ∧
      Native false base b.authority t events (precompute t base n) ∧
      TableAt a (precompute s base n) (2 + n) ∧ TableAt b (precompute t base n) (2 + n) := by
  induction n with
  | zero => exact ⟨[], rfl, .done false base a.authority s, .done false base b.authority t, left, right⟩
  | succ n ih =>
    obtain ⟨before, count, first, second, hereS, hereT⟩ := ih (by omega)
    let i : Fin 16 := ⟨2 + n, by omega⟩
    obtain ⟨afterS, afterT, nextS, nextT⟩ := table_step_public same i (by change 2 ≤ 2 + n; omega) hereS hereT
      (first.keeps_code a.wrapperRights codeS) (second.keeps_code b.wrapperRights codeT)
      (first.keeps_code a.productRights childS) (second.keeps_code b.productRights childT)
    refine ⟨_, ?_, first.append afterS, second.append afterT, nextS, nextT⟩
    rw [List.length_append, count, table_step_count, Nat.succ_mul]

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
