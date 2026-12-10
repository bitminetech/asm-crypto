import Proofs.BlsFpSignBit.X86StandardTrace

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses saveSlots returnSlots staticEvents)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry window push_offset pop_offset)
open Crypto.X86_64 (Event DataByte)

private theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 280) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  have valid := c.stackValid
  have owned : (ownedStack c.cpu).Valid := by
    change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at valid
    change (wideStack c.cpu).base.toNat + 280 ≤ 2 ^ 64
    omega
  exact window true owned c.writeStack off width fits

private theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 288) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window false c.stackValid c.readStack off width fits

private theorem shifted (sp : Val) (off : Nat) (inside : off ≤ 280) :
    sp - BitVec.ofNat 64 off = sp - 280#64 + BitVec.ofNat 64 (280 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 280 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-280#64), show -280#64 + 280#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

private theorem scratch_address (s : Cpu) : locals s = (wideStack s).base + 176#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.before_grants {base : Val} (c : Invocation base) {e : Event}
    (seen : e ∈ observations beforeCall c.cpu) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  rw [prefix_events c.cpu c.live, prefixEvents] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    have offset := shifted (stack c.cpu) (8 * (i + 1)) (by omega)
    rw [atStack, offset] at byte ⊢
    exact stack_write c _ 8 (by omega) p byte
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl <;> cases member

theorem Invocation.branch_grants {base : Val} (c : Invocation base) :
    PermittedAccesses c.authority (entered c.cpu) call [⟨true, (entered c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  have start := entry_facts c.cpu c.live
  constructor
  · rintro _ ⟨i, fit, rfl⟩
    change i < 5 at fit
    rw [start.pc, c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapper_code.code _ (by change 21 + i < 153; omega)
  · intro a member p byte
    obtain rfl := List.mem_singleton.mp member
    have callSlot : locals c.cpu - 8#64 = nestedEntry c.cpu := by
      rw [Crypto.BlsFpCanonical.X86_64.StandardCall.literal_relative, BitVec.add_sub_cancel]
    rw [start.stack, callSlot, call_address c.cpu] at byte
    exact stack_write c 168 8 (by decide) p byte

private theorem second_of_zip {α β : Type} {xs : List α} {ys : List β} {pair : α × β}
    (seen : pair ∈ xs.zip ys) : pair.2 ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at seen
  | cons x xs ih =>
    cases ys with
    | nil => simp at seen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at seen ⊢
      rcases seen with eq | later
      · exact .inl (congrArg Prod.snd eq)
      · exact .inr (ih later)

private theorem static_access {pc : Val} {code : List Instr} {groups : List (List DataAccess)}
    {e : Event} {a : DataAccess} (seen : e ∈ staticEvents pc code groups) (member : a ∈ e.2.2) :
    ∃ accesses ∈ groups, a ∈ accesses := by
  have paired : e.2 ∈ code.zip groups := second_of_zip seen
  exact ⟨e.2.2, second_of_zip paired, member⟩

private theorem sign_access {pc sp out : Val} {e : Event} {a : DataAccess}
    (seen : e ∈ suffixEvents pc sp out) (member : a ∈ e.2.2) :
    (∃ off, off + 8 ≤ 48 ∧ a = ⟨false, (pc + 68790#64) + BitVec.ofNat 64 off, 8⟩) ∨
    (∃ off, off + 8 ≤ 48 ∧ a = ⟨false, sp + BitVec.ofNat 64 off, 8⟩) ∨
    a = ⟨true, out, 8⟩ ∨
    (∃ j ≤ 6, a = ⟨false, sp + 56#64 + BitVec.ofNat 64 (8 * j), 8⟩) := by
  unfold suffixEvents at seen
  rcases List.mem_append.mp seen with before | tail
  · rcases List.mem_append.mp before with subtract | after
    · obtain ⟨group, hits, selected⟩ := static_access subtract member
      simp only [differenceAccesses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hits
      obtain ⟨i, within, branch⟩ := hits
      have bound : i < 6 := by
        rcases within with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rcases branch with first | second
      · subst group
        exact .inl ⟨8 * i, by omega, List.mem_singleton.mp selected⟩
      · subst group
        exact .inr (.inl ⟨8 * i, by omega, List.mem_singleton.mp selected⟩)
    · rcases List.mem_append.mp after with compare | store
      · obtain ⟨group, hits, selected⟩ := static_access compare member
        simp only [compareAccesses, List.mem_map] at hits
        obtain ⟨i, within, rfl⟩ := hits
        have bound : i < 6 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at within
          rcases within with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact .inr (.inl ⟨8 * i, by omega, List.mem_singleton.mp selected⟩)
      · obtain ⟨group, hits, selected⟩ := static_access store member
        simp only [emitAccesses, List.mem_cons, List.not_mem_nil, or_false] at hits
        rcases hits with rfl | rfl | rfl
        · cases selected
        · cases selected
        · exact .inr (.inr (.inl (List.mem_singleton.mp selected)))
  · rcases List.mem_append.mp tail with marking | tail
    · simp only [List.mem_singleton] at marking
      subst e
      cases member
    unfold returnEvents Crypto.BlsFpCanonical.X86_64.StandardCall.suffixEvents at tail
    rcases List.mem_cons.mp tail with rfl | pops
    · cases member
    · exact .inr (.inr (.inr (pop_offset returnSlots _ _ pops member)))

set_option maxRecDepth 16000 in
theorem Invocation.after_grants {base : Val} (c : Invocation base) (result : ChildResult c) {e : Event}
    (seen : e ∈ observations afterCall (childFinish c)) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  have returned := c.child_return result
  rw [suffix_events _ returned.2.2.1 (c.sign_facts result),
    show stack (childFinish c) = locals c.cpu from returned.2.1, returned.1, returned.2.2.2] at seen
  rcases sign_access seen member with ⟨off, fits, address⟩ | ⟨off, fits, address⟩ | address | ⟨j, fits, address⟩
  · have pool : continueAt base + 68790#64 = (constantsRegion base).base := by
      rw [continueAt, pool_location, BitVec.add_assoc]
      rfl
    rw [address, pool] at byte ⊢
    exact window false c.constantsValid c.readConstants off 8 (by change off + 8 ≤ 56; omega) p byte
  · rw [address, scratch_address c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add] at byte ⊢
    exact stack_read c _ 8 (by omega) p byte
  · rw [address] at byte ⊢
    have permitted := window true c.outputValid c.writeOutput 0 8 (by change 0 + 8 ≤ 8; decide) p
    simpa only [BitVec.add_zero] using permitted (by simpa only [BitVec.add_zero] using byte)
  · rw [address, scratch_address c.cpu, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add] at byte ⊢
    exact stack_read c _ 8 (by omega) p byte

end Crypto.BlsFpSignBit.X86_64.StandardCall
