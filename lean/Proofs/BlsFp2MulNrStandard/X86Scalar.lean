import Proofs.BlsFp2MulNrStandard.X86Linked
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.P256.ModAdd.X86_64 (Replay ScheduledExecution)

private def idle (scope : BorrowScope) : Environment scope where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idle_state (scope : BorrowScope) (tick : Nat) (s : Cpu) :
    ({s with mem := (idle scope).memory tick s} : Cpu) = s := by cases s; rfl

private theorem same_outcome {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {scope : BorrowScope} {s native scheduled : Cpu} {ops : List Instr} {events : List Event} {tick : Nat}
    (run : Crypto.BlsFpSub.X86_64.Standard.Replay bytes base a s ops events native)
    (tracked : Crypto.X86_64.FieldReplay.ScheduledExecution Crypto.BlsFpSub.X86_64.Standard.decodeChunk bytes base a (idle scope) tick s events scheduled) : scheduled = native := by
  induction run generalizing scheduled tick with
  | nil =>
    cases tracked
    rfl
  | step _ _ _ _ _ _ ih =>
    cases tracked with
    | step _ _ _ _ _ next =>
      rw [idle_state] at next
      exact ih next

theorem weaken {sha : Bool} {base : Val} {a b : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (family sha base) a s events t) (rights : Subset a b) :
    LinkedReplay (family sha base) b s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

open Crypto.BlsFpSub.X86_64.Standard (Invocation Result run x86Instructions fullCode) in

open private scheduleCall from Proofs.BlsFpSub.X86StandardEqual in
theorem scalar_segment {sha : Bool} {base : Val} (c : Invocation (childBase sha base false)) :
    ∃ events, Crypto.BlsFpSub.X86_64.Standard.Replay x86Instructions (childBase sha base false) c.authority c.cpu fullCode events (run c.cpu) ∧
      LinkedReplay (family sha base) c.authority c.cpu events (run c.cpu) ∧
      Result c (run c.cpu) ∧
      ∀ e ∈ events, CallAccess (Crypto.BlsFpSub.X86_64.Standard.callScope (childBase sha base false) c.cpu)
        (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, replay, tracked, _, result, access⟩ := scheduleCall c (idle _)
  have eq := same_outcome replay tracked
  rw [eq] at result
  exact ⟨events, replay, sub_family replay, result, access⟩

private theorem addition_outcome {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {scope : BorrowScope} {s native scheduled : Cpu} {ops : List Instr} {events : List Event} {tick : Nat}
    (run : Replay bytes base a s ops events native)
    (tracked : ScheduledExecution bytes base a (idle scope) tick s events scheduled) : scheduled = native := by
  induction run generalizing scheduled tick with
  | nil =>
    cases tracked
    rfl
  | step _ _ _ _ _ _ ih =>
    cases tracked with
    | step _ _ _ _ _ next =>
      rw [idle_state] at next
      exact ih next

open Crypto.BlsFpAdd.X86_64.Standard in
theorem addition_segment {sha : Bool} {base : Val} (c : Invocation (childBase sha base true)) :
    ∃ events, Replay x86Instructions (childBase sha base true) c.authority c.cpu fullCode events (run c.cpu) ∧
      LinkedReplay (family sha base) c.authority c.cpu events (run c.cpu) ∧
      Result c (run c.cpu) ∧
      ∀ e ∈ events, CallAccess (Crypto.BlsFpAdd.X86_64.Standard.callScope (childBase sha base true) c.cpu)
        (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, replay, tracked, _, result, access⟩ := scheduleCall c (idle _)
  have eq := addition_outcome replay tracked
  rw [eq] at result
  exact ⟨events, replay, add_family replay, result, access⟩

end Crypto.BlsFp2MulNrStandard.X86_64
