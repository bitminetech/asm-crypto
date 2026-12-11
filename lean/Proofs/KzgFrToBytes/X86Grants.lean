import Proofs.KzgFrToBytes.X86Trace

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses saveSlots returnSlots)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry window push_offset pop_offset within)
open Crypto.X86_64 (Event DataByte)

private theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 232) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  have valid := c.stackValid
  have owned : (ownedStack c.cpu).Valid := by
    change (wideStack c.cpu).base.toNat + 240 ≤ 2 ^ 64 at valid
    change (wideStack c.cpu).base.toNat + 232 ≤ 2 ^ 64
    omega
  exact window true owned c.serialStackWrite off width fits

private theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 240) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window false c.stackValid c.serialStackRead off width fits

private theorem shifted (sp : Val) (off : Nat) (inside : off ≤ 232) :
    sp - BitVec.ofNat 64 off = sp - 232#64 + BitVec.ofNat 64 (232 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 232 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-232#64), show -232#64 + 232#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

private theorem scratch_address (s : Cpu) : locals s = (wideStack s).base + 144#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.before_grants {base : Val} (c : Invocation base) {e : Event}
    (seen : e ∈ observations beforeCall c.cpu) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.serialAuthority.writable p else c.serialAuthority.readable p := by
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
    PermittedAccesses c.serialAuthority (entered c.cpu) call [⟨true, (entered c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  have start := entry_facts c.cpu c.live
  constructor
  · rintro _ ⟨i, fit, rfl⟩
    change i < 5 at fit
    rw [start.pc, c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapper_code.code _ (by change 21 + i < 87; omega)
  · intro a member p byte
    obtain rfl := List.mem_singleton.mp member
    have callSlot : locals c.cpu - 8#64 = nestedEntry c.cpu := by
      rw [Crypto.Kzg.FrCanonical.X86_64.literal_relative, BitVec.add_sub_cancel]
    rw [start.stack, callSlot, call_address c.cpu] at byte
    exact stack_write c 136 8 (by decide) p byte

private theorem encoding_access (indices : List Nat) (bounded : ∀ i ∈ indices, i < 4) (pc sp out : Val)
    {e : Event} {a : DataAccess} (seen : e ∈ encodingEvents indices pc sp out) (member : a ∈ e.2.2) :
    (∃ off, off + 8 ≤ 32 ∧ a = ⟨false, sp + BitVec.ofNat 64 off, 8⟩) ∨
    (∃ off, off + 8 ≤ 32 ∧ a = ⟨true, out + BitVec.ofNat 64 off, 8⟩) := by
  induction indices generalizing pc with
  | nil => simp [encodingEvents] at seen
  | cons i tail ih =>
    change e ∈ limbEvents i pc sp out ++ _ at seen
    rcases List.mem_append.mp seen with step | rest
    · have index := bounded i List.mem_cons_self
      simp only [limbEvents, List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with rfl | rfl | rfl
      · exact .inl ⟨8 * i, by omega, List.mem_singleton.mp member⟩
      · cases member
      · exact .inr ⟨8 * (3 - i), by omega, List.mem_singleton.mp member⟩
    · exact ih (fun j present => bounded j (List.mem_cons_of_mem _ present)) _ rest

set_option maxRecDepth 16000 in
theorem Invocation.after_grants {base : Val} (c : Invocation base) (result : ChildResult c) {e : Event}
    (seen : e ∈ observations afterCall (childFinish c)) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.serialAuthority.writable p else c.serialAuthority.readable p := by
  have returned := c.child_return result
  rw [suffix_events _ (c.encoding_input result), suffixEvents,
    show stack (childFinish c) = locals c.cpu from returned.2.1, returned.1, returned.2.2.2] at seen
  rcases List.mem_append.mp seen with early | pops
  · rcases List.mem_append.mp early with enc | release
    · rcases encoding_access _ (fun i h => List.mem_range.mp h) _ _ _ enc member with
        ⟨off, fits, addr⟩ | ⟨off, fits, addr⟩
      · rw [addr, scratch_address c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add] at byte ⊢
        exact stack_read c _ 8 (by omega) p byte
      · rw [addr] at byte ⊢
        exact window true c.outputValid c.serialOutput off 8 fits p byte
    · obtain rfl := List.mem_singleton.mp release
      cases member
  · obtain ⟨i, fits, addr⟩ := pop_offset returnSlots _ _ pops member
    change i ≤ 6 at fits
    rw [addr, scratch_address c.cpu, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add] at byte ⊢
    exact stack_read c _ 8 (by omega) p byte

end Crypto.Kzg.FrToBytes.X86_64
