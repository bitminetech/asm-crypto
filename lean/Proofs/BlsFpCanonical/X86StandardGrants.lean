import Proofs.BlsFpMul.X86StandardAccess
import Proofs.BlsFpCanonical.X86StandardTrace
import Proofs.BlsFpCanonical.X86StandardFragments

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.Kzg.FrCanonical.X86_64 (observations)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses saveEvents restoreEvents saveSlots returnSlots)
open Crypto.X86_64 (Event DataByte)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.BlsFpMul.X86_64.StandardCall (CallGrants)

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

theorem push_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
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

theorem pop_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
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

theorem grants_from_observations (ops : List Instr) (authority : Authority) (s : Cpu)
    (accesses : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then authority.writable p else authority.readable p))
    (supported : ∀ i ∈ ops, ∀ state, (localAccesses state i).isSome = true) :
    DataGrants authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨as, observed⟩ := Option.isSome_iff_exists.mp (supported i List.mem_cons_self s)
    refine ⟨⟨as, observed, ?_⟩, ih _ ?_ ?_⟩
    · intro a seen p hit
      exact accesses _ List.mem_cons_self a (by simpa only [observed, Option.getD_some] using seen) p hit
    · intro e hit
      exact accesses e (List.mem_cons_of_mem _ hit)
    · exact fun op hit => supported op (List.mem_cons_of_mem _ hit)

theorem window {r : Region} {a : Authority} (write : Bool) (valid : r.Valid)
    (access : ∀ p, r.Contains p → canonical p = true ∧ if write then a.writable p else a.readable p)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, bytes⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < bytes at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access _ (caller_region_contains_offset _ valid _ (by omega))

private theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 168) :
    DataPermitted c.authority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  have valid := c.stackValid
  have owned : (ownedStack c.cpu).Valid := by
    change (wideStack c.cpu).base.toNat + 176 ≤ 2 ^ 64 at valid
    change (wideStack c.cpu).base.toNat + 168 ≤ 2 ^ 64
    omega
  exact window true owned c.writeStack off width fits

private theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 176) :
    DataPermitted c.authority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window false c.stackValid c.readStack off width fits

private theorem shifted (sp : Val) (off : Nat) (inside : off ≤ 168) :
    sp - BitVec.ofNat 64 off = sp - 168#64 + BitVec.ofNat 64 (168 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 168 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-168#64), show -168#64 + 168#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

private theorem local_address (s : Cpu) : locals s = (wideStack s).base + 64#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem link_address (s : Cpu) : nestedEntry s = (wideStack s).base + 56#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem literal_access (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ literalEvents pc sp) (member : a ∈ e.2.2) :
    ∃ off : Nat, off + 8 ≤ 48 ∧ a = ⟨true, sp + BitVec.ofNat 64 off, 8⟩ := by
  simp only [literalEvents, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := List.mem_singleton.mp member; exact ⟨0, by decide, by simp⟩
  · obtain rfl := List.mem_singleton.mp member; exact ⟨8, by decide, rfl⟩
  · obtain rfl := List.mem_singleton.mp member; exact ⟨16, by decide, rfl⟩
  · obtain rfl := List.mem_singleton.mp member; exact ⟨24, by decide, rfl⟩
  · obtain rfl := List.mem_singleton.mp member; exact ⟨32, by decide, rfl⟩
  · obtain rfl := List.mem_singleton.mp member; exact ⟨40, by decide, rfl⟩
  · cases member
  · cases member

theorem Invocation.prefix_grants {base : Val} (c : Invocation base) : DataGrants c.authority beforeCall c.cpu := by
  apply grants_from_observations _ _ _ ?_ (supported_code prefix_checked)
  intro e seen a member p byte
  rw [prefix_events _ c.live, prefixEvents] at seen
  simp only [List.mem_append] at seen
  rcases seen with (push | allocate) | literal
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    have offset := shifted (stack c.cpu) (8 * (i + 1)) (by omega)
    rw [atStack, offset] at byte ⊢
    exact stack_write c _ 8 (by omega) p byte
  · obtain rfl := List.mem_singleton.mp allocate
    cases member
  · obtain ⟨off, fits, atStack⟩ := literal_access _ _ literal member
    have location : stack c.cpu - 104#64 = (wideStack c.cpu).base + 64#64 := local_address c.cpu
    rw [atStack, location, BitVec.add_assoc, ← BitVec.ofNat_add] at byte ⊢
    exact stack_write c _ 8 (by omega) p byte

theorem Invocation.wrapperCode {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.authority :=
  ⟨fun n fits => c.codeRights _ (caller_region_contains_offset _ c.codeValid n fits), c.codeReadOnly⟩

theorem Invocation.multiplyCode {base : Val} (c : Invocation base) :
    Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions (multiplyBase base) c.authority :=
  ⟨fun n fits => c.calleeRights _ (caller_region_contains_offset _ c.calleeValid n fits), c.codeReadOnly⟩

theorem Invocation.call_grants {base : Val} (c : Invocation base) :
    PermittedAccesses c.authority (entered c.cpu) call [⟨true, (entered c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  have start := entry_ready c.cpu c.live
  constructor
  · rintro _ ⟨i, fit, rfl⟩
    change i < 5 at fit
    rw [start.pc, c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by change 73 + i < 93; omega)
  · intro a member p byte
    obtain rfl := List.mem_singleton.mp member
    have callSlot : locals c.cpu - 8#64 = nestedEntry c.cpu := by
      rw [literal_relative, BitVec.add_sub_cancel]
    rw [start.stack, callSlot, link_address] at byte
    exact stack_write c 56 8 (by decide) p byte

theorem Invocation.inner_grants {base : Val} (c : Invocation base) :
    CallGrants c.authority (multiplyBase base) (called c.cpu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off n fits
    rw [c.ready.left]
    exact window false c.inputValid c.readInput off n fits
  · intro off n fits
    rw [c.ready.right, local_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c _ n (by omega)
  · intro off n fits
    rw [c.ready.destination]
    exact window true c.outputValid c.writeOutput off n fits
  · intro off fits
    rw [c.ready.saved_base]
    exact stack_read c off 8 (by omega)
  · intro off fits
    rw [c.ready.saved_base]
    exact stack_write c off 8 (by omega)
  · rw [c.ready.stack, link_address]
    simpa only [BitVec.add_zero] using stack_read c 56 8 (by decide)
  · intro off n floor fits
    have span : (off - Crypto.BlsFpMul.Standard.x86ModulusOffset) + n ≤ (constantsRegion base).bytes := by
      change _ ≤ 56
      omega
    have access := window false c.constantsValid c.readConstants (off - Crypto.BlsFpMul.Standard.x86ModulusOffset) n span
    simpa only [constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le floor] using access

theorem Invocation.tail_grants {base : Val} (c : Invocation base) :
    DataGrants c.authority afterCall (multiplied c.cpu) := by
  apply grants_from_observations _ _ _ ?_ (supported_code suffix_checked)
  intro e seen a member p byte
  rw [tail_events _ c.mul_result.live, suffixEvents] at seen
  rcases List.mem_cons.mp seen with rfl | returns
  · cases member
  obtain ⟨i, fit, atStack⟩ := pop_offset returnSlots _ _ returns member
  change i ≤ 6 at fit
  have restored : stack (multiplied c.cpu) = locals c.cpu := c.return_stack
  rw [atStack, restored, local_address, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add] at byte ⊢
  exact stack_read c _ 8 (by omega) p byte

end Crypto.BlsFpCanonical.X86_64.StandardCall
