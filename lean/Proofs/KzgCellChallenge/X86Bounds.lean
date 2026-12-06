import Proofs.KzgCellChallenge.X86Transcript

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (copyEvents)

theorem events_count (ops : List Instr) (s : Cpu) : (eventsFor ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp only [eventsFor, List.length_cons, ih]

private theorem copies_count (pc source dest : Val) (n : Nat) : (copyEvents pc source dest n).length = n + 1 := by
  simp only [copyEvents, List.length_map, List.length_range]

theorem commitments_count {image : Image} {base : Val} {c : Invocation image base}
    {i n : Nat} {s t : Cpu} {events : List Event} (trace : CommitmentsTrace c i n s t events) :
    events.length = n * 56 := by
  induction trace with
  | nil => rfl
  | snoc prior loop info ih =>
    have size (s : Cpu) : (commitmentEvents s).length = 56 := by
      unfold commitmentEvents
      simp only [List.length_append, events_count, copies_count]
      rfl
    rw [List.length_append, ih, size, Nat.succ_mul]

theorem records_count {image : Image} {base : Val} {c : Invocation image base}
    {i n : Nat} {s t : Cpu} {events : List Event} (trace : RecordsTrace c i n s t events) :
    events.length = n * 2118 := by
  induction trace with
  | nil => rfl
  | snoc prior loop step ih =>
    obtain ⟨u, d, _, _, _, _, _, eq⟩ := step.body
    rw [List.length_append, ih, eq, Nat.succ_mul]
    unfold recordBodyEvents payloadEvents
    simp only [List.length_append, events_count, copies_count]
    rfl

theorem workspace_count {image : Image} {base : Val} {c : Invocation image base}
    {events : List Event} (trace : WorkspaceTrace c events) :
    events.length ≤ 45 + c.args.commitments.size * 56 + c.args.entries.size * 2118 := by
  obtain ⟨_, _, _, _, commits, _, records, _, shape⟩ := trace.phases
  rw [shape]
  have prefixSize : (prepareEvents c.cpu).length = 35 := by
    unfold prepareEvents
    simp only [List.length_append, events_count]
    rfl
  simp only [List.length_append, prefixSize, commitments_count commits, records_count records, events_count]
  change 35 + _ + (2 + 1) + _ + 2 ≤ _
  omega

end Crypto.Kzg.CellChallenge.X86_64
