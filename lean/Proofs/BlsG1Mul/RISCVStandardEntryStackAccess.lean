import Proofs.BlsG1Mul.RISCVStandardEntryWorkspace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem entry_saved_windows (s : CPU) (rights : EntryStackRights s)
    (aligned : (s.reg 2#5).toNat % 16 = 0) :
    (∀ i < 13, (Access.read (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) ∧
    (∀ i < 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) := by
  have valid := saved_valid s rights.valid
  have inside (p) (hit : (savedArea s).Contains p) : (entryStack s).Contains p := by
    rw [saved_slice] at hit
    exact slice_inside _ _ _ rights.valid (by change _ ≤ 2048; decide) (by decide) p hit
  have stack8 : (s.reg 2#5).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), aligned]
  have base8 : (s.reg 2#5 - 112#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, stack8]
    decide
  constructor <;> intro i hi
  · have fits : 8 * i + 8 ≤ 112 := by omega
    have hr := caller_region_read s.mem (savedArea s) valid
      (fun p hp => rights.readable p (inside p hp)) (8 * i) 8 fits
    have hn : (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
        base8, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
      simp
    simpa only [savedArea, Access.permitted, Crypto.RISCV64.Width.bytes, hn, decide_true, Bool.true_and] using hr
  · have fits : 8 * i + 8 ≤ 112 := by omega
    have hw := caller_region_write s.mem (savedArea s) valid
      (fun p hp => rights.writable p (inside p hp)) (8 * i) 8 fits
    have hn : (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
        base8, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
      simp
    simpa only [savedArea, Access.permitted, Crypto.RISCV64.Width.bytes, hn, decide_true, Bool.true_and] using hw

#print axioms entry_saved_windows
end Crypto.BlsG1Mul.Standard.RISCV64
