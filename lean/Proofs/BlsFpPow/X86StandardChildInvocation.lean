import Proofs.BlsFpPow.X86StandardChildFacts

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpPow.X86_64 (localStack)

structure ProductOperands {base : Val} (c : Invocation false base) (site : Site) (s : Cpu) (dst lhs rhs : Slot) : Prop where
  active : s.ms = none
  stack : s.regs.get .rsp = localStack c.cpu
  output : s.regs.get .rdx = (slot c.cpu dst).base
  left : s.regs.get .rdi = (slot c.cpu lhs).base
  right : s.regs.get .rsi = (slot c.cpu rhs).base
  modulus : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords (entryState false base site s) (calleeBase false base) = Crypto.BlsFpNeg.modulusWords
  inverse : Crypto.BlsFpMul.X86_64.StandardCall.constantWord (entryState false base site s) (calleeBase false base) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  reduced : (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (entryState false base site s).mem (slot c.cpu rhs).base).value <
    Crypto.BlsFpNeg.modulus

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
def child_invocation {base : Val} (c : Invocation false base) (site : Site) (s : Cpu) (dst lhs rhs : Slot)
    (differentLeft : dst ≠ lhs) (differentRight : dst ≠ rhs)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) (entryState false base site s)) :
    Crypto.BlsFpMul.X86_64.StandardCall.Invocation (calleeBase false base) := by
  let entry := entryState false base site s
  let access := childAuthority (calleeBase false base) entry c.authority
  have dest : Crypto.BlsFpMul.X86_64.StandardCall.resultRegion entry = slot c.cpu dst := by
    change Region.mk (entry.regs.get .rdx) 48 = _
    rw [child_register false _ _ _ _ (by decide), args.output]
    rfl
  have first : Crypto.BlsFpMul.X86_64.StandardCall.leftRegion entry = slot c.cpu lhs := by
    change Region.mk (entry.regs.get .rdi) 48 = _
    rw [child_register false _ _ _ _ (by decide), args.left]
    rfl
  have second : Crypto.BlsFpMul.X86_64.StandardCall.rightRegion entry = slot c.cpu rhs := by
    change Region.mk (entry.regs.get .rsi) 48 = _
    rw [child_register false _ _ _ _ (by decide), args.right]
    rfl
  have geometry := child_geometry (accelerated := false) (base := base) site args.stack
  have stageGeometry := staged_child_geometry (accelerated := false) (base := base) site args.stack
  have save := stageGeometry.1
  have link := stageGeometry.2.1
  have stack := geometry.2.2
  change Crypto.BlsFpMul.X86_64.StandardCall.stackRegion entry = multiplicationFrame c.cpu at stack
  have slotRead (i : Slot) (p : Val) (inside : (slot c.cpu i).Contains p) := c.stackRead p (slot_in_frame c i inside)
  have codeAccess (p : Val) (inside : (productArea false base).Contains p) : canonical p = true ∧ c.authority.executable p := by
    unfold Region.Contains at inside
    change (calleeBase false base).toNat ≤ p.toNat ∧
      p.toNat < (calleeBase false base).toNat + byteLength Crypto.BlsFpMul.Standard.x86Instructions at inside
    have offset : p.toNat - (calleeBase false base).toNat < byteLength Crypto.BlsFpMul.Standard.x86Instructions := by
      omega
    have address : (calleeBase false base) + BitVec.ofNat 64 (p.toNat - (calleeBase false base).toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      have distance : p.toNat - (calleeBase false base).toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt distance,
        Nat.add_sub_of_le inside.1, Nat.mod_eq_of_lt p.isLt]
    simpa only [address] using (c.productRights.code _ offset)
  refine {
    cpu := entry
    authority := access
    pc := rfl
    live := args.active
    code := code
    stackAligned := nested_aligned c site args.stack
    leftAligned := first.symm ▸ slot_aligned c lhs
    rightAligned := second.symm ▸ slot_aligned c rhs
    resultAligned := dest.symm ▸ slot_aligned c dst
    poolAligned := c.poolAligned
    codeExtent := c.productExtent
    codeAccess := fun p inCode => ⟨(codeAccess p inCode).1, child_authority_code inCode (codeAccess p inCode).2⟩
    executableReadOnly := fun p execute write => c.productRights.separate p execute.1 write.1
    left := ⟨first.symm ▸ slot_valid c lhs, fun p h => ⟨(slotRead lhs p (first ▸ h)).1, child_authority_left h (slotRead lhs p (first ▸ h)).2⟩⟩
    right := ⟨second.symm ▸ slot_valid c rhs, fun p h => ⟨(slotRead rhs p (second ▸ h)).1, child_authority_right h (slotRead rhs p (second ▸ h)).2⟩⟩
    pool := ⟨c.constants.extent, fun p h => ⟨(c.constants.read p h).1, child_authority_pool h (c.constants.read p h).2⟩⟩
    stackExtent := stack.symm ▸ child_stack_valid c
    stackResult := by rw [stack, dest]; exact child_stack_slot c dst
    scratch := ⟨save.symm ▸ child_save_valid c, fun p h => by
      have grant := c.stackRead p (child_save_in_frame c (save ▸ h))
      exact ⟨grant.1, child_authority_scratch_read h grant.2⟩⟩
    scratchWrite := fun p h => by
      have grant := c.stackWrite p (child_save_in_frame c (save ▸ h))
      exact ⟨grant.1, child_authority_scratch_write h grant.2⟩
    scratchLeft := ?_
    scratchRight := ?_
    scratchPool := fun p h => c.stackPool p ⟨child_save_in_frame c (save ▸ h.1), h.2⟩
    link := ⟨link.symm ▸ child_return_valid c, fun p h => by
      have grant := c.stackRead p (child_link_in_frame c (link ▸ h))
      exact ⟨grant.1, child_authority_link h grant.2⟩⟩
    resultExtent := dest.symm ▸ slot_valid c dst
    resultWrite := fun p h => by
      have grant := c.stackWrite p (slot_in_frame c dst (dest ▸ h))
      exact ⟨grant.1, child_authority_output h grant.2⟩
    permissions := child_authority_scoped _ _ _
    returnCanonical := (nested_return false base site s).symm ▸ return_canonical c site
    modulusImage := args.modulus
    inverseImage := args.inverse
    leftAlias := by rw [dest, first]; exact slots_disjoint c dst lhs differentLeft
    rightAlias := by rw [dest, second]; exact slots_disjoint c dst rhs differentRight
    rightBound := by rw [second]; exact args.reduced }
  · rw [save, first]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega)
      (by change 64 + 48 * lhs.val + 48 ≤ 936; have := lhs.isLt; omega)
  · rw [save, second]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega)
      (by change 64 + 48 * rhs.val + 48 ≤ 936; have := rhs.isLt; omega)

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
