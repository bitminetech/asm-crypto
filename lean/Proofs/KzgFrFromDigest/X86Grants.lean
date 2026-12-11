import Proofs.KzgFrFromDigest.X86Trace

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte)
open Crypto.Keccak256 (byteLength)

private theorem window {authority : Authority} {r : Region} {write : Bool}
    (valid : r.Valid) (allowed : ∀ p, r.Contains p →
      canonical p = true ∧ (if write then authority.writable p else authority.readable p))
    (off width : Nat) (within : off + width ≤ r.bytes) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted authority ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨i, hi, rfl⟩
  change i < width at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allowed _ (caller_region_contains_offset _ valid _ (by omega))

private theorem write_valid {base : Val} (c : Invocation base) : (ownedStack c.cpu).Valid := by
  have full := c.stackValid
  change (wideStack c.cpu).base.toNat + 136 ≤ 2 ^ 64
  change (wideStack c.cpu).base.toNat + 144 ≤ 2 ^ 64 at full
  omega

theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 144) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := false) c.stackValid c.serialStackRead off width within

theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 136) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := true) (write_valid c) c.serialStackWrite off width within

private theorem stack_at (s : Cpu) (off : Nat) (fits : off ≤ 136) :
    stack s - BitVec.ofNat 64 off = (wideStack s).base + BitVec.ofNat 64 (136 - off) := by
  change stack s - BitVec.ofNat 64 off = (stack s - 136#64) + BitVec.ofNat 64 (136 - off)
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 136 off (by omega) fits]
  bv_omega


theorem Invocation.mul_grants {base : Val} (c : Invocation base) :
    Crypto.Kzg.FrMul.X86_64.CallGrants c.serialAuthority (multiplyBase base) (called c.cpu) := by
  constructor
  · intro off width fits
    have pos : locals c.cpu = (wideStack c.cpu).base + 48#64 := stack_at c.cpu 88 (by decide)
    rw [c.ready.left, pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c (48 + off) width (by omega)
  · intro off width fits
    rw [c.ready.right]
    exact window (write := false) c.radixValid c.serialRadix off width fits
  · intro off width fits
    rw [c.ready.destination]
    exact window (write := true) c.outputValid c.serialOutput off width fits
  · intro off fits
    rw [c.ready.saved_base]
    exact stack_read c off 8 (by omega)
  · intro off fits
    rw [c.ready.saved_base]
    exact stack_write c off 8 (by omega)
  · rw [c.ready.stack, show nestedEntry c.cpu = (wideStack c.cpu).base + 40#64 from stack_at c.cpu 96 (by decide)]
    exact stack_read c 40 8 (by decide)
  · intro off width atLeast fits
    have room : off - Crypto.Kzg.FrMul.x86ModulusOffset + width ≤ 40 := by omega
    have grant := window (write := false) c.constantsValid c.serialConstants _ _ room
    simpa only [constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le atLeast] using grant

theorem Invocation.wrapperCode {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.serialAuthority :=
  ⟨fun j inside => c.serialCode _ (caller_region_contains_offset _ c.codeValid _ inside), c.codeReadOnly⟩

theorem Invocation.calleeCode {base : Val} (c : Invocation base) :
    CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.serialAuthority :=
  ⟨fun j inside => c.serialCallee _ (caller_region_contains_offset _ c.calleeValid _ inside), c.codeReadOnly⟩

theorem Invocation.edge_grant {base : Val} (c : Invocation base) :
    Crypto.HMACSHA256.X86_64.PermittedAccesses c.serialAuthority (entered c.cpu) call
      [⟨true, (entered c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  have ready := entry_ready c.cpu c.live c.inputFrame
  refine ⟨?_, ?_⟩
  · rintro _ ⟨off, inside, rfl⟩
    change off < 5 at inside
    rw [ready.pc, c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by change 74 + off < 94; omega)
  · intro a present p hit
    have shape := List.mem_singleton.mp present
    subst a
    have loc : (entered c.cpu).regs.get .rsp - 8#64 = (wideStack c.cpu).base + 40#64 := by
      rw [ready.stack, locals, BitVec.sub_sub]
      exact stack_at c.cpu 96 (by decide)
    rw [loc] at hit ⊢
    exact stack_write c 40 8 (by decide) p hit

private theorem input_read {base : Val} (c : Invocation base) (off : Nat) (within : off + 8 ≤ 32) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority
      ⟨false, c.cpu.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ :=
  window (write := false) c.inputValid c.serialInput off 8 within

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem Invocation.entry_grants {base : Val} (c : Invocation base) :
    DataGrants c.serialAuthority beforeCall c.cpu := by
  apply grants_of_observes (observe_entry c.cpu c.live)
  intro e member access part ptr hit
  simp only [entryEvents, beforeCall, prologue, Crypto.HMACSHA256.X86_64.saveSlots, prepareOperands,
    decodeWord, fromAddresses, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst e
  all_goals simp only [slot, List.mem_singleton, List.not_mem_nil] at part
  all_goals subst access
  all_goals first
    | change DataByte ⟨true, stack c.cpu - _, 8⟩ ptr at hit
      rw [stack_at c.cpu _ (by decide)] at hit
      exact stack_write c _ _ (by decide) _ hit
    | exact input_read c 24 (by decide) ptr hit
    | exact input_read c 16 (by decide) ptr hit
    | exact input_read c 8 (by decide) ptr hit
    | exact input_read c 0 (by decide) ptr (by simpa only [BitVec.add_zero] using hit)

attribute [local irreducible] multiplied

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.tail_grants {base : Val} (c : Invocation base) :
    DataGrants c.serialAuthority afterCall (multiplied c.cpu) := by
  apply grants_of_observes (observe_tail _ c.mul_result.live)
  intro e member access part ptr hit
  simp only [tailEvents, afterCall, Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots,
    fromAddresses, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;> subst e
  all_goals simp only [slot, List.mem_singleton, List.not_mem_nil] at part
  all_goals subst access
  all_goals
    rw [c.return_stack, show locals c.cpu = (wideStack c.cpu).base + 48#64 from stack_at c.cpu 88 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add] at hit
    exact stack_read c _ _ (by decide) _ hit

end Crypto.Kzg.FrFromDigest.X86_64
