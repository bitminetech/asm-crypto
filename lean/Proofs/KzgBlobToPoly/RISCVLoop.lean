import Proofs.KzgBlobToPoly.RISCVProgress

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op observations)

private theorem event_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons first tail ih => simp only [observations, List.length_cons, ih]
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
private theorem success_fixed (s : CPU) (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) :
    (clearedStatus (tested s)).reg r = s.reg r := by
  have eq : clearedStatus (tested s) = ((tested s).put 10#5 0).advance 2 := rfl
  rw [eq, test_effect]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl
  all_goals simp (config := {decide := true}) only [reg_advance, reg_put, if_false]

private theorem checked_fixed (s : CPU) (r : Reg) :
    (checkedStatus s).reg r = s.reg r := by
  rw [checkedStatus, status_effect, reg_advance]

private theorem resume_fixed (s : CPU) (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) :
    (nextState s).reg r = s.reg r := by
  rw [nextState, next_effect]
  change ((checkedStatus s).put 20#5 _).reg r = _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl
  all_goals simp (config := {decide := true}) only [reg_put, if_false, checked_fixed]

structure LoopResult {base : Addr} (c : Invocation base) (s out : CPU) (i : Nat)
    (events : List (List Access)) : Prop where
  path : Path base s events out
  exit : ExitPoint c out
  budget : events.length ≤ 2048 * (c.n - i) + 3
  status : out.reg 10#5 = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r

private theorem complete_status {base : Addr} (c : Invocation base)
    (all : (outputs c).length = c.n) : BlobToPoly.status (inputs c) = 0 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_pos all

private theorem incomplete_status {base : Addr} (c : Invocation base)
    (notAll : (outputs c).length < c.n) : BlobToPoly.status (inputs c) = 10 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_neg (ne_of_lt notAll)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem loop {base : Addr} (c : Invocation base) {s : CPU} {i : Nat}
    (point : Cursor c s i) (progress : Progress c s i) (validSoFar : i ≤ (outputs c).length) :
    ∃ out events, LoopResult c s out i events := by
  induction fuel : (outputs c).length - i generalizing s i with
  | zero =>
    have firstBad : i = (outputs c).length := by omega
    by_cases complete : i = c.n
    · have lastPoint : Cursor c s c.n := complete ▸ point
      obtain ⟨ran, done, status, memory⟩ := exit_on_success lastPoint progress.resources
      have bound : (successfulTailTrace s).length ≤ 3 := by
        simp only [successfulTailTrace, List.length_append, event_length]
        decide +kernel
      have finalProgress := progress.with_memory memory
      refine ⟨_, _, ran, done, ?_, status.trans (complete_status c (firstBad.symm.trans complete)).symm, ?_, success_fixed _⟩
      · omega
      · exact firstBad ▸ finalProgress
    · have hi : i < c.n := by have := outputs_bounded c; omega
      obtain ⟨bad, events, step⟩ := iteration point hi progress.resources
      have rejected := progress.reject step firstBad hi
      have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_rejects c firstBad hi)
      have code : bad.reg 10#5 = 10 := by
        rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
        rfl
      obtain ⟨ran, done, status, memory⟩ := exit_on_reject point step rejected.resources code
      have lastLen : (failingTailTrace bad).length ≤ 2 := by
        simp only [failingTailTrace, event_length]
        decide +kernel
      have held := rejected.with_memory memory
      refine ⟨_, _, step.path.append ran, done, ?_,
        status.trans (incomplete_status c (by omega)).symm, firstBad ▸ held,
        fun r hit => (checked_fixed _ r).trans (step.fixed r hit)⟩
      · rw [List.length_append]
        have stepBudget := step.bounded
        have small : Crypto.Kzg.FrFromBytes.RISCV64.stepBound ≤ 2000 := by decide +kernel
        omega
  | succ more ih =>
    have inside : i < (outputs c).length := by omega
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    obtain ⟨accepted, events, step⟩ := iteration point hi progress.resources
    have updated := progress.accept step inside
    have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_accepts c inside)
    rw [getElem?_pos (outputs c) i inside] at parsed
    have ok : accepted.reg 10#5 = 0 := by
      rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
      rfl
    obtain ⟨latch, next, memory⟩ := resume point step updated.resources ok
    have jumpLen : (resumeTrace accepted).length ≤ 4 := by
      simp only [resumeTrace, failingTailTrace, List.length_append, event_length]
      decide +kernel
    obtain ⟨out, final, tail⟩ := ih next (updated.with_memory memory) (by omega) (by omega)
    refine ⟨out, _, (step.path.append latch).append tail.path, tail.exit, ?_, tail.status, tail.output,
      fun r hit => (tail.fixed r hit).trans ((resume_fixed _ r hit).trans (step.fixed r hit))⟩
    rw [List.length_append, List.length_append]
    have stepBudget := step.bounded
    have small : Crypto.Kzg.FrFromBytes.RISCV64.stepBound ≤ 2000 := by decide +kernel
    have restBudget := tail.budget
    omega

end Crypto.Kzg.BlobToPoly.RISCV64
