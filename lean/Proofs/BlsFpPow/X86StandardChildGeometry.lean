import Proofs.BlsFpPow.X86StandardInvocation

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (localStack)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.Keccak256 (byteLength)

def childSave (s : Cpu) : Region := regionSlice (frame s) 0 56
def childReturn (s : Cpu) : Region := regionSlice (frame s) 56 8

theorem nested_stack {accelerated : Bool} {base : Val} (site : Site) {s entry : Cpu} (sp : entry.regs.get .rsp = localStack s) :
    (entryState accelerated base site entry).regs.get .rsp = (childReturn s).base := by
  rw [(call_restores_address accelerated site base entry).2, innerStack, sp]
  change s.regs.get .rsp - 48#64 - 824#64 - 8#64 = s.regs.get .rsp - 936#64 + 56#64
  bv_omega

theorem child_geometry {accelerated : Bool} {base : Val} (site : Site) {s entry : Cpu} (sp : entry.regs.get .rsp = localStack s) :
    let callee := entryState accelerated base site entry
    Crypto.BlsFpMul.X86_64.scratchRegion callee = childSave s ∧
      Crypto.BlsFpMul.X86_64.linkRegion callee = childReturn s ∧
      Crypto.BlsFpMul.X86_64.stackRegion callee = multiplicationFrame s := by
  have atLink := nested_stack (accelerated := accelerated) (base := base) site sp
  have bottom : Crypto.BlsFpMul.X86_64.savedBase (entryState accelerated base site entry) = (frame s).base := by
    rw [Crypto.BlsFpMul.X86_64.savedBase, atLink]
    change (frame s).base + 56#64 - 56#64 = _
    exact BitVec.add_sub_cancel _ _
  refine ⟨?_, ?_, ?_⟩
  · simp [Crypto.BlsFpMul.X86_64.scratchRegion, childSave, regionSlice, bottom]
  · unfold Crypto.BlsFpMul.X86_64.linkRegion childReturn
    rw [atLink]
    rfl
  · simp [Crypto.BlsFpMul.X86_64.stackRegion, multiplicationFrame, regionSlice, bottom]

theorem staged_child_geometry {accelerated : Bool} {base : Val} (site : Site) {s entry : Cpu}
    (sp : entry.regs.get .rsp = localStack s) :
    let callee := entryState accelerated base site entry
    Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion callee = childSave s ∧
    Crypto.BlsFpMul.X86_64.StandardCall.linkRegion callee = childReturn s ∧
    Crypto.BlsFpMul.X86_64.ADX.scratchRegion callee = childSave s ∧
    Crypto.BlsFpMul.X86_64.ADX.linkRegion callee = childReturn s := by
  obtain ⟨save, link, _⟩ := child_geometry (accelerated := accelerated) (base := base) site sp
  exact ⟨save, link, save, link⟩

theorem child_save_valid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : (childSave c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 56 ≤ 936; decide)

theorem child_return_valid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : (childReturn c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 56 + 8 ≤ 936; decide)

theorem child_save_in_frame {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {p : Val} (inside : (childSave c.cpu).Contains p) :
    (frame c.cpu).Contains p := regionSlice_inside _ _ _ c.frame_valid (by change 56 ≤ 936; decide) _ inside

theorem child_link_in_frame {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {p : Val} (inside : (childReturn c.cpu).Contains p) :
    (frame c.cpu).Contains p := regionSlice_inside _ _ _ c.frame_valid (by change 56 + 8 ≤ 936; decide) _ inside

theorem child_stack_valid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : (multiplicationFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 64 ≤ 936; decide)

theorem child_stack_slot {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Slot) :
    (multiplicationFrame c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega)
    (by change 64 + 48 * i.val + 48 ≤ 936; have := i.isLt; omega)

theorem call_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (site : Site) {s : Cpu}
    (pc : s.rip = callAddress base site) (stack : s.regs.get .rsp = localStack c.cpu)
    (extent : siteOffset site + 5 ≤ byteLength (instructions accelerated)) :
    PermittedAccesses c.authority s (call accelerated site) [⟨true, innerStack s, 8⟩] := by
  constructor
  · rintro _ ⟨i, fits, rfl⟩
    change i < 5 at fits
    rw [pc, callAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperRights.code _ (by omega)
  · rintro access member _ ⟨i, fits, eq⟩
    obtain rfl := List.mem_singleton.mp member
    subst_vars
    have link : innerStack s = (childReturn c.cpu).base := by
      rw [← (call_restores_address accelerated site base s).2]
      exact nested_stack (accelerated := accelerated) site stack
    change i < 8 at fits
    change canonical (innerStack s + BitVec.ofNat 64 i) = true ∧ c.authority.writable (innerStack s + BitVec.ofNat 64 i)
    rw [link]
    exact c.stackWrite _ (child_link_in_frame c (caller_region_contains_offset _ (child_return_valid c) i fits))

set_option maxRecDepth 14000 in
theorem call_bound (accelerated : Bool) : ∀ site : Site, siteOffset site + 5 ≤ byteLength (instructions accelerated) := by cases accelerated <;> decide +kernel

end Crypto.BlsFpPow.X86_64.Standard
