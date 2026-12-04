import Proofs.BlsG2Neg.X86WrapperTrace
import Proofs.BlsG2Neg.X86Returned
import Proofs.BlsG2Neg.X86Fragments

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsG1Neg.X86_64 (copyEvents copyEventsSeries grants_from_observations)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)
open Crypto.HMACSHA256.X86_64
  (frameEnterEvents frameReturnEvents saveEvents restoreEvents saveSlots returnSlots)
open Crypto.X86_64 (Event DataByte)
open Crypto.Keccak256 (byteLength)

private theorem supported_code {offset : Nat} {ops : List Instr} (checked : checkFragment offset ops = true) :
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

private theorem copying_grants {base : Val} (c : Invocation base) (pc : Val) (i : Fin 3)
    {e : Event} {a : DataAccess} {p : Val}
    (here : e ∈ copyEventsSeries pc (Crypto.BlsG2Neg.coordinate (source c.cpu) i)
      (Crypto.BlsG2Neg.coordinate (destination c.cpu) i) 12)
    (belongs : a ∈ e.2.2) (byte : DataByte a p) :
    canonical p = true ∧ if a.write then c.authority.writable p else c.authority.readable p := by
  rcases copy_event_offsets 12 _ _ _ here belongs with ⟨j, fits, rfl⟩ | ⟨j, fits, rfl⟩
  · have read := checked_span _ (Crypto.BlsG2Neg.coordinate_valid c.sourceExtent i) (8 * j)
      (by change 8 * j + 8 ≤ 96; omega) byte
    exact c.permitsRead _ (.inl (Crypto.BlsG2Neg.coordinate_inside c.sourceExtent i read))
  · have write := checked_span _ (Crypto.BlsG2Neg.coordinate_valid c.destinationExtent i) (8 * j)
      (by change 8 * j + 8 ≤ 96; omega) byte
    exact c.permitsWrite _ (.inl (Crypto.BlsG2Neg.coordinate_inside c.destinationExtent i write))

private theorem frame_write {base : Val} (c : Invocation base) (offset : Nat) (fit : offset + 8 ≤ 128)
    {p : Val} (byte : DataByte ⟨true, (frameRegion c.cpu).base + BitVec.ofNat 64 offset, 8⟩ p) :
    canonical p = true ∧ c.authority.writable p :=
  c.permitsWrite p (.inr (checked_span _ c.frameExtent offset fit byte))

private theorem frame_read {base : Val} (c : Invocation base) (offset : Nat) (fit : offset + 8 ≤ 128)
    {p : Val} (byte : DataByte ⟨false, (frameRegion c.cpu).base + BitVec.ofNat 64 offset, 8⟩ p) :
    canonical p = true ∧ c.authority.readable p :=
  c.permitsRead p (.inr (.inr (.inl (checked_span _ c.frameExtent offset fit byte))))

theorem direct_call_grants {base : Val} (c : Invocation base) (r : Prepared c) :
    Crypto.HMACSHA256.X86_64.PermittedAccesses c.authority (prepared c.cpu) call
      [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  constructor
  · rintro p ⟨i, valid, rfl⟩
    change i < 5 at valid
    rw [r.pc, callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : x86CallOffset + 5 ≤ byteLength x86Instructions := by decide +kernel
    exact (c.codeRights .wrapper).code _ (by change _ < byteLength x86Instructions; omega)
  · intro a here p byte
    obtain rfl := List.mem_singleton.mp here
    rw [r.stack, BitVec.sub_sub, show 56#64 + 8#64 = 64#64 by decide +kernel] at byte
    have site : (frameRegion c.cpu).base + BitVec.ofNat 64 64 = stack c.cpu - 64#64 := by
      unfold frameRegion
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact frame_write c 64 (by decide) (site.symm ▸ byte)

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

private theorem push_grants {base : Val} (c : Invocation base) {e : Event} {a : DataAccess} {p : Val}
    (seen : e ∈ frameEnterEvents .key c.cpu.rip (stack c.cpu)) (belongs : a ∈ e.2.2) (byte : DataByte a p) :
    canonical p = true ∧ if a.write then c.authority.writable p else c.authority.readable p := by
  rw [frameEnterEvents, List.mem_append] at seen
  rcases seen with push | allocation
  · obtain ⟨i, fits, relation⟩ := push_offset saveSlots _ _ push belongs
    change i < 6 at fits
    have shift : stack c.cpu - BitVec.ofNat 64 (8 * (i + 1)) =
        (frameRegion c.cpu).base + BitVec.ofNat 64 (128 - 8 * (i + 1)) := by
      have within : 8 * (i + 1) ≤ 128 := by omega
      change _ = stack c.cpu - 128#64 + _
      rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 128 (8 * (i + 1)) (by omega) within]
      change _ = stack c.cpu - 128#64 + (128#64 - BitVec.ofNat 64 (8 * (i + 1)))
      simp only [BitVec.sub_eq_add_neg]
      rw [BitVec.add_assoc, ← BitVec.add_assoc (-128#64), show -128#64 + 128#64 = 0#64 by decide +kernel,
        BitVec.zero_add]
    rw [relation, shift] at byte ⊢
    exact frame_write c _ (by omega) byte
  · obtain rfl := List.mem_singleton.mp allocation
    cases belongs

theorem prefix_grants {base : Val} (c : Invocation base) : DataGrants c.authority beforeCall c.cpu := by
  change Crypto.BlsG1Neg.X86_64.DataGrants c.authority beforeCall c.cpu
  apply grants_from_observations
  · intro e he a ha p hit
    rw [prefix_events _ c.live, prefixEvents] at he
    simp only [List.mem_append] at he
    rcases he with ((((((frame | moves) | xSetup) | copyX) | zSetup) | copyZ) | arguments)
    · exact push_grants c frame ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at moves
      rcases moves with rfl | rfl <;> cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at xSetup
      rcases xSetup with rfl | rfl <;> cases ha
    · have rx (x : Val) : Crypto.BlsG2Neg.coordinate x 0 = x := BitVec.add_zero x
      exact copying_grants c _ 0 (by simpa only [rx] using copyX) ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at zSetup
      rcases zSetup with rfl | rfl <;> cases ha
    · exact copying_grants c _ 2 copyZ ha hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at arguments
      rcases arguments with rfl | rfl <;> cases ha
  · exact supported_code prefix_checked

theorem suffix_grants {base : Val} (c : Invocation base) (f : Fp2Returned c) :
    DataGrants c.authority afterCall (afterFp2 c.cpu) := by
  change Crypto.BlsG1Neg.X86_64.DataGrants c.authority afterCall (afterFp2 c.cpu)
  apply grants_from_observations
  · intro e he a ha p hit
    rw [exit_events _ f.live, f.stack] at he
    rw [frameReturnEvents] at he
    rcases List.mem_cons.mp he with rfl | pops
    · cases ha
    obtain ⟨i, fits, relation⟩ := pop_offset returnSlots _ _ pops ha
    change i ≤ 6 at fits
    have delta : stack c.cpu - 56#64 + Crypto.HMACSHA256.X86_64.HmacRoutine.key.locals +
        BitVec.ofNat 64 (8 * i) = (frameRegion c.cpu).base + BitVec.ofNat 64 (80 + 8 * i) := by
      change stack c.cpu - 56#64 + 8#64 + _ = stack c.cpu - 128#64 + _
      simp only [BitVec.sub_eq_add_neg, BitVec.ofNat_add, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-56#64), ← BitVec.add_assoc (-128#64),
        show -56#64 + 8#64 = -128#64 + 80#64 by decide +kernel]
    rw [relation, delta] at hit ⊢
    by_cases link : i = 6
    · subst i
      have addr : (frameRegion c.cpu).base + BitVec.ofNat 64 (80 + 8 * 6) = (returnRegion c.cpu).base + 0#64 := by
        change stack c.cpu - 128#64 + 128#64 = stack c.cpu + 0#64
        rw [BitVec.sub_add_cancel, BitVec.add_zero]
      rw [addr] at hit
      exact c.permitsRead _ (.inr (.inl (checked_span _ c.returnExtent 0 (show 0 + 8 ≤ 8 by decide) hit)))
    · exact frame_read c _ (by omega) hit
  · exact supported_code suffix_checked

end Crypto.BlsG2Neg.X86_64
