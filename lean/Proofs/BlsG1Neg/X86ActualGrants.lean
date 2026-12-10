import Proofs.BlsG1Neg.X86ActualTrace

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)
open Crypto.BlsG1Neg.X86_64 (copyEventsSeries copyEvents observations grants_from_observations)
open Crypto.HMACSHA256.X86_64 (saveEvents restoreEvents saveSlots returnSlots)
open Crypto.X86_64 (Event DataByte)

private theorem supported_code {accelerated : Bool} {offset : Nat} {ops : List Instr} (checked : checkFragment accelerated offset ops = true) :
    ∀ i ∈ ops, ∀ s, (localAccesses s i).isSome = true := by
  induction ops generalizing offset with
  | nil => simp
  | cons head tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    intro i there s
    rcases List.mem_cons.mp there with rfl | later
    · have shape := wrapper_form checked.1.1.2
      cases shape with
      | scalar supported =>
        obtain ⟨form, same⟩ := supported
        rcases i with ⟨op, width⟩
        change op = form.op at same
        subst op
        cases form
        case count => rename_i increment width operand; cases increment <;> rfl
        all_goals rfl
      | negate same => subst i; rfl
    · exact ih checked.2 i later s

private theorem checked_span (r : Region) (valid : r.Valid) (offset : Nat)
    (fit : offset + 8 ≤ r.bytes) {write : Bool} {p : Val}
    (byte : DataByte ⟨write, r.base + BitVec.ofNat 64 offset, 8⟩ p) : r.Contains p := by
  obtain ⟨j, hj, rfl⟩ := byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change j < 8 at hj; omega)

private theorem copy_event_offsets (n : Nat) (pc src dst : Val) {e : Event} {a : DataAccess}
    (here : e ∈ copyEventsSeries pc src dst n) (belongs : a ∈ e.2.2) :
    (∃ i < n, a = ⟨false, src + BitVec.ofNat 64 (8 * i), 8⟩) ∨
    (∃ i < n, a = ⟨true, dst + BitVec.ofNat 64 (8 * i), 8⟩) := by
  induction n generalizing pc src dst with
  | zero => simp [copyEventsSeries] at here
  | succ n ih =>
    rw [copyEventsSeries, List.mem_append] at here
    rcases here with first | later
    · simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl
      · obtain rfl := List.mem_singleton.mp belongs
        exact .inl ⟨0, by omega, by simp⟩
      · obtain rfl := List.mem_singleton.mp belongs
        exact .inr ⟨0, by omega, by simp⟩
      · cases belongs
      · cases belongs
    · rcases ih _ _ _ later with ⟨i, within, effect⟩ | ⟨i, within, effect⟩
      · refine .inl ⟨i + 1, by omega, ?_⟩
        rw [effect, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
      · refine .inr ⟨i + 1, by omega, ?_⟩
        rw [effect, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]

private theorem copying_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (pc : Val) (i : Fin 3)
    {e : Event} {a : DataAccess} {p : Val}
    (here : e ∈ copyEventsSeries pc (Crypto.BlsG1Neg.ARM64.coordinate (xSource c.cpu) i)
      (Crypto.BlsG1Neg.ARM64.coordinate (xDestination c.cpu) i) 6)
    (belongs : a ∈ e.2.2) (byte : DataByte a p) :
    canonical p = true ∧ if a.write then c.authority.writable p else c.authority.readable p := by
  rcases copy_event_offsets 6 _ _ _ here belongs with ⟨j, fits, rfl⟩ | ⟨j, fits, rfl⟩
  · have read := checked_span _ (Crypto.BlsG1Neg.ARM64.coordinate_valid c.sourceExtent i) (8 * j)
      (by change 8 * j + 8 ≤ 48; omega) byte
    exact c.permitsRead _ (.inl (Crypto.BlsG1Neg.ARM64.coordinate_inside c.sourceExtent i read))
  · have write := checked_span _ (Crypto.BlsG1Neg.ARM64.coordinate_valid c.destinationExtent i) (8 * j)
      (by change 8 * j + 8 ≤ 48; omega) byte
    exact c.permitsWrite _ (.inl (Crypto.BlsG1Neg.ARM64.coordinate_inside c.destinationExtent i write))

private theorem frame_write {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (offset : Nat) (fit : offset + 8 ≤ 112)
    {p : Val} (byte : DataByte ⟨true, (frameRegion c.cpu).base + BitVec.ofNat 64 offset, 8⟩ p) :
    canonical p = true ∧ c.authority.writable p :=
  c.permitsWrite p (.inr (checked_span _ c.frameExtent offset fit byte))

private theorem frame_read {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (offset : Nat) (fit : offset + 8 ≤ 112)
    {p : Val} (byte : DataByte ⟨false, (frameRegion c.cpu).base + BitVec.ofNat 64 offset, 8⟩ p) :
    canonical p = true ∧ c.authority.readable p :=
  c.permitsRead p (.inr (.inr (.inl (checked_span _ c.frameExtent offset fit byte))))

private theorem push_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ saveEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i < slots.length, a = ⟨true, sp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ := by
  induction slots generalizing pc sp with
  | nil => simp [saveEvents] at seen
  | cons item tail ih =>
    obtain ⟨register, len⟩ := item
    rw [saveEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 8 + 8 * (i + 1) = 8 * (i + 1 + 1) by omega]

private theorem pop_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ restoreEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i ≤ slots.length, a = ⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction slots generalizing pc sp with
  | nil =>
    obtain rfl := List.mem_singleton.mp seen
    obtain rfl := List.mem_singleton.mp belongs
    exact ⟨0, by simp, by simp⟩
  | cons item tail ih =>
    rw [restoreEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]

private theorem push_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {e : Event} {a : DataAccess} {p : Val}
    (seen : e ∈ entryEvents c.cpu.rip (c.cpu.regs.get .rsp)) (belongs : a ∈ e.2.2) (byte : DataByte a p) :
    canonical p = true ∧ if a.write then c.authority.writable p else c.authority.readable p := by
  rw [entryEvents, List.mem_append] at seen
  rcases seen with push | allocation
  · obtain ⟨i, fits, relation⟩ := push_offset saveSlots _ _ push belongs
    change i < 6 at fits
    have shift : c.cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) =
        (frameRegion c.cpu).base + BitVec.ofNat 64 (112 - 8 * (i + 1)) := by
      have within : 8 * (i + 1) ≤ 112 := by omega
      change _ = c.cpu.regs.get .rsp - 112#64 + _
      rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 112 (8 * (i + 1)) (by omega) within]
      change _ = c.cpu.regs.get .rsp - 112#64 + (112#64 - BitVec.ofNat 64 (8 * (i + 1)))
      simp only [BitVec.sub_eq_add_neg]
      rw [BitVec.add_assoc, ← BitVec.add_assoc (-112#64), show -112#64 + 112#64 = 0#64 by decide +kernel,
        BitVec.zero_add]
    rw [relation, shift] at byte ⊢
    exact frame_write c _ (by omega) byte
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at allocation
    rcases allocation with rfl | rfl | rfl <;> cases belongs


private theorem stage_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    {e : Event} {a : DataAccess} {p : Val}
    (here : e ∈ copyEventsSeries (c.cpu.rip + 211#64) (c.cpu.regs.get .rdi + 48#64) (c.cpu.regs.get .rsp - 104#64) 6)
    (belongs : a ∈ e.2.2) (byte : DataByte a p) :
    canonical p = true ∧ if a.write then c.authority.writable p else c.authority.readable p := by
  rcases copy_event_offsets 6 _ _ _ here belongs with ⟨j, fits, rfl⟩ | ⟨j, fits, rfl⟩
  · have read := checked_span _ (Crypto.BlsG1Neg.ARM64.coordinate_valid c.sourceExtent 1) (8 * j)
      (by change 8 * j + 8 ≤ 48; omega) (by simpa [xSource, Crypto.BlsG1Neg.ARM64.coordinateRegion,
        Crypto.BlsG1Neg.ARM64.coordinate] using byte)
    exact c.permitsRead _ (.inl (Crypto.BlsG1Neg.ARM64.coordinate_inside c.sourceExtent 1 read))
  · have hit : DataByte ⟨true, (frameRegion c.cpu).base + BitVec.ofNat 64 (8 + 8 * j), 8⟩ p := by
      have addr : (frameRegion c.cpu).base + BitVec.ofNat 64 (8 + 8 * j) =
          (c.cpu.regs.get .rsp - 104#64) + BitVec.ofNat 64 (8 * j) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        congr 1
        change c.cpu.regs.get .rsp - 112#64 + 8#64 = c.cpu.regs.get .rsp - 104#64
        bv_decide
      rw [addr]
      exact byte
    exact frame_write c _ (by omega) hit

set_option maxRecDepth 8192 in
theorem Invocation.prefixGrants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    DataGrants c.authority beforeCall c.cpu := by
  apply grants_from_observations
  · intro e he a ha p hit
    rw [prefix_events _ c.live, prefixEvents] at he
    simp only [List.mem_append] at he
    rcases he with ((((((((frame | xSetup) | copyX) | zSetup) | copyZ) | ySetup) | copyY) | arguments))
    · exact push_grants c frame ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at xSetup
      rcases xSetup with rfl | rfl <;> cases ha
    · have rx (x : Val) : Crypto.BlsG1Neg.ARM64.coordinate x 0 = x := BitVec.add_zero x
      exact copying_grants c _ 0 (by simpa only [rx, xSource, xDestination] using copyX) ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at zSetup
      rcases zSetup with rfl | rfl <;> cases ha
    · exact copying_grants c _ 2 (by simpa [xSource, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using copyZ) ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ySetup
      rcases ySetup with rfl | rfl <;> cases ha
    · exact stage_grants c copyY ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at arguments
      rcases arguments with rfl | rfl <;> cases ha
  · exact supported_code (prefix_checked accelerated)

set_option maxRecDepth 8192 in
theorem Invocation.suffixGrants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    DataGrants c.authority afterCall (afterFp accelerated c.cpu) := by
  apply grants_from_observations
  · intro e he a ha p hit
    rw [exit_events _ c.childSerial.2.1, c.childSerial.2.2.2.1, exitEvents] at he
    rcases List.mem_cons.mp he with rfl | rest
    · cases ha
    rcases List.mem_cons.mp rest with rfl | pops
    · cases ha
    obtain ⟨i, fits, relation⟩ := pop_offset returnSlots _ _ pops ha
    change i ≤ 6 at fits
    have delta : stageAddress c.cpu + 56#64 + BitVec.ofNat 64 (8 * i) =
        (frameRegion c.cpu).base + BitVec.ofNat 64 (64 + 8 * i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      simp only [stageAddress, frameRegion]
      bv_decide
    rw [relation, delta] at hit ⊢
    by_cases link : i = 6
    · subst i
      have addr : (frameRegion c.cpu).base + BitVec.ofNat 64 (64 + 8 * 6) = (returnRegion c.cpu).base + 0#64 := by
        simp only [frameRegion, returnRegion]
        bv_decide
      rw [addr] at hit
      exact c.permitsRead _ (.inr (.inl (checked_span _ c.returnExtent 0 (show 0 + 8 ≤ 8 by decide) hit)))
    · exact frame_read c _ (by omega) hit
  · exact supported_code (suffix_checked accelerated)

#print axioms Invocation.suffixGrants
#print axioms Invocation.prefixGrants
end Crypto.BlsG1Neg.X86Profiles
