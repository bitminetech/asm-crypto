import Proofs.BlsFp2Sgn0.RISCVTail

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU Reg)
open Crypto.Poly1305.RISCV64 (Op observations execute_keeps_register)

private abbrev runCore := Crypto.Poly1305.RISCV64.execute

def events {base : Addr} (c : Invocation base) (middle last : CPU) (low high : List (List Access)) :=
  observations firstTransfer c.cpu ++ low ++ betweenEvents middle ++ high ++ observations exitCode last

structure Path {base : Addr} (c : Invocation base) (middle last : CPU) (low high : List (List Access)) : Prop where
  first : ChildPoint c false (calledFirst c)
  second : ChildPoint c true (calledSecond c middle)
  firstTrace : ComponentTrace first low
  secondTrace : ComponentTrace second high
  afterFirst : AfterFirst c middle
  secondFacts : SecondFacts c middle
  beforeEmit : BeforeEmit c last
  result : TailResult c (finished last)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), (finished last).reg r = c.cpu.reg r
  linked : LinkedRun base c.cpu (events c middle last low high) (finished last)

private theorem fixed_code (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) :
    (firstTransfer.all (fun i => !(i.target == some r)) = true) ∧
    (lowScan.all (fun i => !(i.target == some r)) = true) ∧
    ((loopCode 6).all (fun i => !(i.target == some r)) = true) ∧
    (secondTransfer.all (fun i => !(i.target == some r)) = true) ∧
    (exitCode.all (fun i => !(i.target == some r)) = true) := by
  have checked : ∀ r ∈ ([3#5, 4#5] : List Reg),
      (firstTransfer.all (fun i => !(i.target == some r)) = true) ∧
      (lowScan.all (fun i => !(i.target == some r)) = true) ∧
      ((loopCode 6).all (fun i => !(i.target == some r)) = true) ∧
      (secondTransfer.all (fun i => !(i.target == some r)) = true) ∧
      (exitCode.all (fun i => !(i.target == some r)) = true) := by decide +kernel
  exact checked r held

private theorem flag_keeps_fixed (s : CPU) (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) :
    (flagOp.step s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl <;> simp [flagOp, Crypto.AES128CTR.RISCV64.Op.step, CPU.advance, CPU.put, CPU.reg]

theorem middle_fixed {base : Addr} {c : Invocation base} {s : CPU} (ready : AfterFirst c s) (r : Reg)
    (held : r ∈ ([3#5, 4#5] : List Reg)) : (calledSecond c s).reg r = s.reg r := by
  obtain ⟨_, scanFixed, loopFixed, lastFixed, _⟩ := fixed_code r held
  rw [← second_effect ready, execute_keeps_register _ _ r lastFixed, flag_keeps_fixed _ r held]
  exact (execute_keeps_register _ _ r loopFixed).trans (execute_keeps_register _ _ r scanFixed)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem native_path {base : Addr} (c : Invocation base) : ∃ middle last low high, Path c middle last low high := by
  obtain ⟨_, first, gate₁, rfl⟩ := first_path c
  obtain ⟨mid, low, lower, q₁, lo⟩ := gate₁.native
  have entered := first_returns q₁
  obtain ⟨step, gate₂, state⟩ := second_path (first.append lower) entered
  obtain ⟨last, high, upper, q₂, hi⟩ := gate₂.native
  have nested := (first.append lower).append step
  have through := nested.append upper
  have ready := second_returns state q₁ q₂ first nested
  obtain ⟨tail, result⟩ := tail_native through ready q₂.statusCode (saved_correct q₁ q₂ ready)
  have fixed (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) : (finished last).reg r = c.cpu.reg r := by
    obtain ⟨entry, _, _, _, exit⟩ := fixed_code r held
    have head : (calledFirst c).reg r = c.cpu.reg r := by
      rw [← first_effect c]
      exact execute_keeps_register _ _ r entry
    rw [← execute_exit last, execute_keeps_register _ _ r exit, q₂.fixed r held,
      middle_fixed entered r held, q₁.fixed r held, head]
  exact ⟨mid, last, low, high, gate₁, gate₂, lo, hi, entered, state, ready, result, fixed, through.append tail⟩

def stepBound : Nat :=
  firstTransfer.length + lowScan.length + (loopCode 6).length + 1 + secondTransfer.length + exitCode.length +
    2 * Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound

private theorem count_events (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => simp only [observations, List.length_cons, ih]

theorem Path.bounded {base : Addr} {c : Invocation base} {middle last : CPU} {low high : List (List Access)}
    (path : Path c middle last low high) : (events c middle last low high).length ≤ stepBound := by
  have lo := path.firstTrace.length_le
  have hi := path.secondTrace.length_le
  simp only [events, betweenEvents, flagEvents, List.length_singleton, List.length_append, count_events, stepBound]
  omega

end Crypto.BlsFp2Sgn0.RISCV64
