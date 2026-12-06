import Proofs.Ed25519PublicKey.RISCV64PointMask
import Proofs.Ed25519PublicKey.PointLoop
import Proofs.Ed25519PublicKey.PruningBytes

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (selectionBit)

def scalarByte (value index : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (value / 2 ^ (8 * index))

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

theorem scalarBit_reference (s : CPU) (value : Nat) (i : Fin 256)
    (index : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 (i.val / 8)) = scalarByte value (i.val / 8)) :
    scalarBit s = value.testBit i.val := by
  unfold scalarBit maskBits
  dsimp only
  rw [index, (scalarIndexParts i).1, BitVec.add_comm (BitVec.ofNat 64 (i.val / 8)), word, (scalarIndexParts i).2,
    BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_setWidth]
  simp only [show i.val % 8 < 64 by omega, true_and]
  exact byte_bit value i

private theorem choiceBit (value total n : Nat) :
    decide (selectionBit value total n = 1) = value.testBit (total - (n + 1)) := by
  unfold selectionBit
  exact Nat.testBit_eq_decide_div_mod_eq.symm

theorem scalarBit_round (s : CPU) (value n : Nat) (within : n < 256)
    (index : s.reg 18#5 = BitVec.ofNat 64 (255 - n))
    (word : s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 ((255 - n) / 8)) = scalarByte value ((255 - n) / 8)) :
    scalarBit s = decide (selectionBit value 256 n = 1) := by
  have same : 256 - (n + 1) = 255 - n := by omega
  rw [choiceBit, same]
  exact scalarBit_reference s value ⟨255 - n, by omega⟩ index word

theorem scalarByte_pruned (digest : Vector UInt8 64) (i : Fin 32) :
    (prunedBytes digest)[i.val].toBitVec = scalarByte (Crypto.Ed25519.PublicKey.pruneScalar digest) i.val := by
  rw [prunedBytes_reference, EthLib.Base.ByteOrder.toLE_eq_div, Vector.getElem_ofFn]
  unfold scalarByte
  rw [Nat.pow_mul]
  rfl

end Crypto.Ed25519.PublicKey.RISCV64
