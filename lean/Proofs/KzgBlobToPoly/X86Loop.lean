import Proofs.KzgBlobToPoly.X86Progress

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

private abbrev event_length := wrapperEvents_length
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
structure LoopResult {base : Val} (c : Invocation base) (s out : Cpu) (i : Nat)
    (events : List Event) : Prop where
  path : LinkedReplay (family base) c.authority s events out
  exit : ExitPoint c out
  budget : events.length ≤ 512 * (c.n - i) + 3
  status : out.regs.get .rax = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length

private theorem complete_status {base : Val} (c : Invocation base)
    (all : (outputs c).length = c.n) : BlobToPoly.status (inputs c) = 0 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_pos all

private theorem incomplete_status {base : Val} (c : Invocation base)
    (notAll : (outputs c).length < c.n) : BlobToPoly.status (inputs c) = 10 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_neg (ne_of_lt notAll)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem loop {base : Val} (c : Invocation base) {s : Cpu} {i : Nat}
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
      refine ⟨_, _, ran, done, ?_, status.trans (complete_status c (firstBad.symm.trans complete)).symm, ?_⟩
      · omega
      · exact firstBad ▸ finalProgress
    · have hi : i < c.n := by have := outputs_bounded c; omega
      obtain ⟨bad, events, step⟩ := iteration point hi progress.resources
      have rejected := progress.reject step firstBad hi
      have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_rejects c firstBad hi)
      have code : bad.regs.get .rax = 10 := by
        rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
        rfl
      obtain ⟨ran, done, status, memory⟩ := exit_on_reject point step rejected.resources code
      have lastLen : (failingTailTrace bad).length ≤ 2 := by
        simp only [failingTailTrace, event_length]
        decide +kernel
      have held := rejected.with_memory memory
      refine ⟨_, _, step.path.append ran, done, ?_,
        status.trans (incomplete_status c (by omega)).symm, firstBad ▸ held⟩
      · rw [List.length_append]
        have stepBudget := step.bound
        have small : Crypto.Kzg.FrFromBytes.X86_64.stepBound ≤ 500 := by decide +kernel
        omega
  | succ more ih =>
    have inside : i < (outputs c).length := by omega
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    obtain ⟨accepted, events, step⟩ := iteration point hi progress.resources
    have updated := progress.accept step inside
    have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_accepts c inside)
    rw [getElem?_pos (outputs c) i inside] at parsed
    have ok : accepted.regs.get .rax = 0 := by
      rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
      rfl
    obtain ⟨latch, next, memory⟩ := resume point step updated.resources ok
    have jumpLen : (resumeTrace accepted).length ≤ 4 := by
      simp only [resumeTrace, failingTailTrace, List.length_append, event_length]
      decide +kernel
    obtain ⟨out, final, tail⟩ := ih next (updated.with_memory memory) (by omega) (by omega)
    refine ⟨out, _, (step.path.append latch).append tail.path, tail.exit, ?_, tail.status, tail.output⟩
    rw [List.length_append, List.length_append]
    have stepBudget := step.bound
    have small : Crypto.Kzg.FrFromBytes.X86_64.stepBound ≤ 500 := by decide +kernel
    have restBudget := tail.budget
    omega

end Crypto.Kzg.BlobToPoly.X86_64
