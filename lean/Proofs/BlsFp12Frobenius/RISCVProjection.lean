import Proofs.BlsFp12Frobenius.RISCVHalfword
import Models.RISCV64SailDecodeAES
import Models.RISCV64SailBoard

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

def frobeniusInstruction (decoded : Nat × instruction) :
    Option Crypto.BlsFp12Frobenius.RISCV64.Op := do
  match decoded.2 with
  | .LOAD (off, base, dst, true, 2) =>
    guard (decoded.1 = 4)
    return .unsignedHalfword (index dst) (index base) off
  | _ => return .ordinary (← aesInstruction decoded)

private theorem page_base (a : Addr) :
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

theorem scalarDataRAM_halfword (s : RegisterMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0)
    (alignment : a.toNat % 2 = 0) : ScalarDataRAM s a 2 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    apply beq_iff_eq.mpr
    change ((a.toNat : Int).tmod (2 : Int)) = 0
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.ofNat_tmod, alignment]
    rfl
  · have noPageSplit :
        a &&& 0xfffffffffffff000#64 = (a + 1#64) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [page_base, page_base, BitVec.toNat_add]
      have evenResidue : (a.toNat % 4096) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4096)]
        exact alignment
      have bound := a.isLt
      change a.toNat / 4096 * 4096 = (a.toNat + 1) % 2^64 / 4096 * 4096
      omega
    have lastByte : Sail.BitVec.subInt (Sail.BitVec.addInt a 2) 1 = a + 1#64 := by
      change a + 2#64 - 1#64 = _
      bv_omega
    unfold split_on_page_boundary
    have castTwo : ((2 : Nat) : Int) = 2 := rfl
    rw [castTwo, lastByte]
    let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
    have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
    change (if (a &&& pageMask) == ((a + 1#64) &&& pageMask)
      then pure (2, 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, beq_iff_eq.mpr noPageSplit]
    rfl

theorem board_halfword {m : RegisterMachine} (board : ScalarBoard m) (a : Addr)
    (aligned : a.toNat % 2 = 0) : ScalarDataRAM m a 2 :=
  scalarDataRAM_halfword m a board.security aligned

end Crypto.RISCV64.SailPort
