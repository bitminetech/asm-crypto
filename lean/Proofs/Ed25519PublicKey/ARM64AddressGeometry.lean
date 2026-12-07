import Reference.SHA512Block

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

theorem subAligned (sp : Word) (n : Nat) (fits : n ≤ sp.toNat) (multiple : n % 16 = 0)
    (aligned : sp &&& 15#64 = 0#64) : (sp - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  have bound : n < 2^64 := Nat.lt_of_le_of_lt fits sp.isLt
  have asNat := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at asNat
  have raw : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have usable : BitVec.ofNat 64 n ≤ sp := BitVec.le_def.mpr (by rwa [raw])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub_of_le usable, raw]
  change (sp.toNat - n) % 16 = 0
  change sp.toNat % 16 = 0 at asNat
  omega

theorem copyOffset (base : Nat) (i : Fin 4) (small : base + 128 ≤ 4096) :
    (BitVec.ofNat 12 (base + 32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (base + 32 * i.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2^12 < 2^64))]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show base + 32 * i.val < 4096 by have := i.isLt; omega),
    Nat.mod_eq_of_lt (show base + 32 * i.val < 2^64 by have := i.isLt; omega)]

end Crypto.Ed25519.PublicKey.ARM64
