import Proofs.Ed25519PublicKey.ARM64PointMask
import Proofs.Ed25519PublicKey.RISCV64ScalarBits

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte)

private theorem byte_bit (value : Nat) (i : Fin 256) :
    (scalarByte value (i.val / 8)).getLsbD (i.val % 8) = value.testBit i.val := by
  have low : i.val % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold scalarByte BitVec.getLsbD
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have quotient : i.val % 8 + 8 * (i.val / 8) = i.val := Nat.mod_add_div _ _
  simp [low, quotient]

private theorem scalarIndexParts : ∀ i : Fin 256,
    (BitVec.ofNat 64 i.val >>> 3) = BitVec.ofNat 64 (i.val / 8) ∧
    ((BitVec.ofNat 64 i.val &&& 7#64).toNat % 64) = i.val % 8 := by decide +kernel

theorem scalarSelected_reference (s : Arm64.State) (value : Nat) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (word : s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 (i.val / 8)) = scalarByte value (i.val / 8)) :
    scalarSelected s = value.testBit i.val := by
  unfold scalarSelected scalarAddress
  rw [index, (scalarIndexParts i).1, word, (scalarIndexParts i).2,
    BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_setWidth]
  simp only [show i.val % 8 < 64 by omega, true_and]
  exact byte_bit value i

theorem scalarSelected_round (s : Arm64.State) (value n : Nat) (within : n < 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 (255 - n))
    (word : s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 ((255 - n) / 8)) = scalarByte value ((255 - n) / 8)) :
    scalarSelected s = decide (value / 2 ^ (255 - n) % 2 = 1) := by
  rw [← Nat.testBit_eq_decide_div_mod_eq]
  exact scalarSelected_reference s value ⟨255 - n, by omega⟩ index word

end Crypto.Ed25519.PublicKey.ARM64
