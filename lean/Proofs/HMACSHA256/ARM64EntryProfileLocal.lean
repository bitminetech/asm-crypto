import Proofs.HMACSHA256.ARM64NativeExecution
import Proofs.HMACSHA256.ARM64EntryExecution

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported

set_option maxRecDepth 8192

/-- Every retired PC of this span lies in the public routine itself. -/
def EntryLocalTrace (base : Addr) (trace : List InstructionObservation) : Prop :=
  ∀ e ∈ trace, ∃ off : Nat, off + 4 ≤ entry.image.size ∧
    e.pc = routineAddress base entry + BitVec.ofNat 64 off

theorem EntryLocalTrace.append {base : Addr} {a b : List InstructionObservation}
    (left : EntryLocalTrace base a) (right : EntryLocalTrace base b) :
    EntryLocalTrace base (a ++ b) := by
  intro e found
  rcases List.mem_append.mp found with ha | hb
  · exact left e ha
  · exact right e hb

private theorem fetch_from_entry {base : Addr} {p : Arm64.Program} {s : Arm64.State}
    {i : Arm64.Instr} (fetch : p.fetchMem s.mem s.pc = some i) :
    (programAt entry (routineAddress base entry)).fetchMem s.mem s.pc = some i := by
  unfold Arm64.Program.fetchMem at fetch ⊢
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  rename_i _ sourceAligned sourceExec
  simp only [programAt, Arm64.Program.ofSvc, Arm64.Program.externAt?, sourceAligned,
    sourceExec, if_false]
  exact fetch

theorem NativeExecution.entry_local {base : Addr} {s out : Arm64.State}
    {trace : List InstructionObservation} (run : NativeExecution base s trace out)
    (inside : EntryLocalTrace base trace) :
    RoutineLocalSteps (programAt entry (routineAddress base entry)) s trace out := by
  induction run with
  | nil => exact .nil _
  | @cons p i s out rest _ allowed running fetched _ ih =>
    obtain ⟨off, fit, pc⟩ := inside _ List.mem_cons_self
    exact .step allowed running ⟨off, by simpa only [programAt, List.length_map, Array.length_toList] using fit, pc⟩
      (fetch_from_entry fetched) (ih (fun e member => inside e (List.mem_cons_of_mem _ member)))

theorem LinkedExecution.entry_local {base : Addr} {s out : Arm64.State}
    {trace : List InstructionObservation} (run : LinkedExecution base s trace out)
    (live : out.status = .Running) (inside : EntryLocalTrace base trace) :
    RoutineLocalSteps (programAt entry (routineAddress base entry)) s trace out :=
  (run.native_execution live).entry_local inside

theorem entry_key_call_local (base sp : Addr) :
    EntryLocalTrace base (entryKeyCallEvents base sp) := by
  intro e found
  simp only [entryKeyCallEvents, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl
  · exact ⟨0x48, by decide, rfl⟩
  · exact ⟨0x4c, by decide, by simp only [BitVec.add_assoc]; rfl⟩
  · exact ⟨0x50, by decide, by simp only [BitVec.add_assoc]; rfl⟩

theorem entry_finish_call_local (base sp : Addr) :
    EntryLocalTrace base (entryFinishCallEvents base sp) := by
  intro e found
  simp only [entryFinishCallEvents, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · exact ⟨0x100, by decide, rfl⟩
  · exact ⟨0x104, by decide, by simp only [BitVec.add_assoc]; rfl⟩
  · exact ⟨0x108, by decide, by simp only [BitVec.add_assoc]; rfl⟩
  · exact ⟨0x10c, by decide, by simp only [BitVec.add_assoc]; rfl⟩

theorem entry_success_local (base sp : Addr) : EntryLocalTrace base (entrySuccessEvents base sp) := by
  intro e found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨0x110, by decide, rfl⟩

private theorem copy_guard_local (base sp : Addr) (wide take : Bool) :
    EntryLocalTrace base (copyGuardEvents wide take
      (routineAddress base entry + (if wide then 0xd4#64 else 0xec#64)) sp) := by
  intro e found
  cases wide
  · simp only [copyGuardEvents, Bool.false_eq_true, if_false, List.mem_singleton] at found
    subst e
    exact ⟨0xec, by decide, rfl⟩
  · simp only [copyGuardEvents, if_true, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · exact ⟨0xd4, by decide, rfl⟩
    · exact ⟨0xd8, by decide, by simp only [BitVec.add_assoc]; rfl⟩

private theorem copy_cycle_local (base sp src dst : Addr) (wide : Bool) :
    EntryLocalTrace base (copyCycleEvents wide true
      (routineAddress base entry + (if wide then 0xd4#64 else 0xec#64)) sp src dst) := by
  rw [copyCycleEvents, if_pos (show true = true from rfl)]
  apply (copy_guard_local base sp wide true).append
  intro e found
  cases wide
  · simp only [copyBodyEvents, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl
    · exact ⟨0xf0, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xf4, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xf8, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xfc, by decide, by simp only [BitVec.add_assoc]; rfl⟩
  · simp only [copyBodyEvents, if_true, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl
    · exact ⟨0xdc, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xe0, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xe4, by decide, by simp only [BitVec.add_assoc]; rfl⟩
    · exact ⟨0xe8, by decide, by simp only [BitVec.add_assoc]; rfl⟩

private theorem copy_iterations_local (base sp src dst : Addr) (wide : Bool) (n : Nat) :
    EntryLocalTrace base (copyIterationEvents wide
      (routineAddress base entry + (if wide then 0xd4#64 else 0xec#64)) sp src dst n) := by
  induction n with
  | zero => simp [EntryLocalTrace, copyIterationEvents]
  | succ n ih =>
    exact ih.append (copy_cycle_local base sp _ _ wide)

theorem entry_copy_local (base sp src dst : Addr) (n : Nat) :
    EntryLocalTrace base (copyPayloadEvents (routineAddress base entry + 0xd4#64) sp src dst n) := by
  unfold copyPayloadEvents
  simp only [BitVec.add_assoc]
  exact (((copy_iterations_local base sp src dst true (n / 8)).append
    (copy_guard_local base sp true false)).append
    (copy_iterations_local base sp _ _ false (n % 8))).append
    (copy_guard_local base sp false false)

private theorem from_pc_offsets {base : Addr} {events : List InstructionObservation}
    (offsets : List Nat) (bounds : ∀ i ∈ offsets, i + 4 ≤ entry.image.size)
    (pcs : events.map (·.pc) = offsets.map (fun i => routineAddress base entry + BitVec.ofNat 64 i)) :
    EntryLocalTrace base events := by
  intro e member
  have found := List.mem_map_of_mem (f := InstructionObservation.pc) member
  rw [pcs] at found
  obtain ⟨off, listed, same⟩ := List.mem_map.mp found
  exact ⟨off, bounds off listed, same.symm⟩

private theorem entry_frame_enter_local (base sp : Addr) :
    EntryLocalTrace base (frameEnterEvents (routineAddress base entry) sp 160#64) := by
  apply from_pc_offsets [0, 4, 8, 12, 16, 20, 24]
  · simp (config := {maxDischargeDepth := 32}) only [List.mem_cons, List.not_mem_nil, or_false]
    intro i h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change [routineAddress base entry, _, _, _, _, _, _] =
      [routineAddress base entry + 0#64, _, _, _, _, _, _]
    simp only [BitVec.add_zero, BitVec.add_assoc]
    rfl

private theorem entry_arguments_local (base sp scratch msg : Addr) :
    EntryLocalTrace base (entryArgumentEvents
      (routineAddress base entry + 0x1c#64) sp scratch msg) := by
  apply from_pc_offsets [0x1c, 0x20, 0x24, 0x28, 0x2c, 0x30, 0x34]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro i h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [entryArgumentEvents, List.map_map]
    change [_, _, _, _, _, _, _] = _
    simp only [BitVec.add_assoc]
    rfl

private theorem entry_guard_local (base sp : Addr) (capacity count : Nat) :
    EntryLocalTrace base (entryGuardEvents (routineAddress base entry + 0x38#64) sp capacity count) := by
  by_cases h : capacity < 96
  · rw [entryGuardEvents, if_pos h]
    apply from_pc_offsets [0x38, 0x3c]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro i h
      rcases h with rfl | rfl <;> decide
    · simp only [guardPairEvents, List.map_cons, List.map_nil, BitVec.add_assoc]
      rfl
  · rw [entryGuardEvents, if_neg h]
    apply from_pc_offsets [0x38, 0x3c, 0x40, 0x44]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro i h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · simp only [guardPairEvents, List.cons_append, List.nil_append, List.map_cons, List.map_nil, BitVec.add_assoc]
      rfl

theorem entry_prefix_local (base : Addr) (s : Arm64.State) (capacity count : Nat)
    (pc : s.pc = routineAddress base entry) :
    EntryLocalTrace base (entryPrefixEvents base s capacity count) := by
  simp only [entryPrefixEvents, pc]
  exact ((entry_frame_enter_local base _).append (entry_arguments_local base _ _ _)).append
    (entry_guard_local base _ capacity count)

theorem entry_return_local (base : Addr) (s : Arm64.State) :
    EntryLocalTrace base (entryReturnEvents base s) := by
  apply from_pc_offsets [0x114, 0x118, 0x11c, 0x120, 0x124, 0x128, 0x12c]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro i h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change [_, _, _, _, _, _, _] = _
    simp only [BitVec.add_assoc]
    rfl

private theorem localSteps_entryTrace {base : Addr} {s out : Arm64.State}
    {trace : List InstructionObservation}
    (run : RoutineLocalSteps (programAt entry (routineAddress base entry)) s trace out) :
    EntryLocalTrace base trace := by
  induction run with
  | nil => simp [EntryLocalTrace]
  | @step i s out rest _ _ place _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | h
    · exact place
    · exact ih e h

theorem InnerTrace.entry_local {base : Addr} {s : Arm64.State} {message : Crypto.Reference.ByteList}
    {trace : List InstructionObservation} (shape : InnerTrace base s message trace)
    (pc : s.pc = routineAddress base entry + 0x54#64)
    (loaded : (programAt entry (routineAddress base entry)).CodeLoaded s.mem) :
    EntryLocalTrace base trace := by
  obtain ⟨a, _⟩ := routine_range_observes pc (by decide) loaded (by decide +kernel)
    shape.writeHeader shape.headerLive
  obtain ⟨b, _⟩ := routine_range_observes shape.headerPC (by decide) (a.keeps_code loaded)
    (by decide +kernel) shape.mask shape.maskedLive
  obtain ⟨c, _⟩ := routine_range_observes shape.maskedPC (by decide) (b.keeps_code (a.keeps_code loaded))
    (by decide +kernel) shape.pad shape.paddedLive
  obtain ⟨d, _⟩ := routine_range_observes shape.paddedPC (by decide)
    (c.keeps_code (b.keeps_code (a.keeps_code loaded))) (by decide +kernel) shape.prepareCopy shape.copyLive
  rw [shape.trace]
  exact ((((localSteps_entryTrace a).append (localSteps_entryTrace b)).append (localSteps_entryTrace c)).append
    (localSteps_entryTrace d)).append (entry_copy_local base _ _ _ _)

end Crypto.HMACSHA256.ARM64
