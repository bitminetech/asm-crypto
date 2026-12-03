import Models.RISCV64SailMemoryInstructions

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 =
    a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

theorem scalarDataRAM_of_aligned (s : RAMState) (a : Addr) (w : Width)
    (mask : s.regs.get? Register.mseccfg = some 0)
    (alignment : a.toNat % w.bytes = 0) : ScalarDataRAM s a w.bytes := by
  refine ⟨mask, ?_, ?_⟩
  · simp [is_aligned_vaddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, alignment]
  · have unshift (w : Width) : a + BitVec.ofNat 64 w.bytes - 1 =
        a + BitVec.ofNat 64 (w.bytes - 1) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      cases w <;> rfl
    have bound := a.isLt
    have page :
        a &&& 0xfffffffffffff000#64 =
          (a + BitVec.ofNat 64 w.bytes - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % w.bytes = 0 := by
        rw [Nat.mod_mod_of_dvd _ (show w.bytes ∣ 4096 by cases w <;> decide)]
        exact alignment
      cases w <;> simp only [Width.bytes] at alignment lower ⊢ <;> omega
    have sameWidth : Sail.BitVec.addInt a w.bytes = a + BitVec.ofNat 64 w.bytes := by
      simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    unfold split_on_page_boundary
    rw [sameWidth, minusOne]
    let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
    have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
    have inPage :
        ((a &&& 0xfffffffffffff000#64) ==
          ((a + BitVec.ofNat 64 w.bytes - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    change (if (a &&& pageMask) == ((a + BitVec.ofNat 64 w.bytes - 1) &&& pageMask)
      then pure (↑w.bytes, 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl


#print axioms scalarDataRAM_of_aligned

end Crypto.RISCV64.SailPort
