import Proofs.AES128GCMAE.ARMInitialMemory
import Proofs.AES128CTR.ARM64EncryptExecution
import Proofs.ARM64.ImportedExit
import Mathlib.Tactic.IntervalCases

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.AES128CTR (blockInWords)
open Crypto.AES128CTR.ARM64 (planeFrom)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (read32_byte)
open Crypto.Reference (GcmIv gcmJ0)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (Block inc)

def blockAt (m : Arm64.Memory) (p : Addr) : Block :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))

theorem block_words_at (s : State) (p : Addr) (block : Fin 4) :
    blockInWords (planeFrom s p) block = blockAt s.mem (p + BitVec.ofNat 64 (16 * block.val)) := by
  apply Vector.ext
  intro i bound
  let lane := 16 * block.val + i
  let byte : Fin 8 := ⟨lane % 8, Nat.mod_lt _ (by decide)⟩
  have index : 8 * (lane / 8) + lane % 8 = 16 * block.val + i := by dsimp [lane]; omega
  simp only [blockInWords, blockAt, Vector.getElem_ofFn, planeFrom]
  congr 1
  rw [show (s.mem.read64 (p + BitVec.ofNat 64 (8 * (lane / 8)))).extractLsb' (8 * (lane % 8)) 8 =
      s.mem.read8 (p + BitVec.ofNat 64 (8 * (lane / 8)) + BitVec.ofNat 64 (lane % 8)) from
    read64_byte s.mem _ byte]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, index, BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem bytes_from_iv_low (m : Arm64.Memory) (p : Addr) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, m.read8 (p + BitVec.ofNat 64 i.val) = iv[i].toBitVec) (i : Fin 8) :
    (m.read64 p).extractLsb' (8 * i.val) 8 = iv[i.val].toBitVec := by
  rw [read64_byte]
  exact encoded ⟨i.val, by have := i.isLt; omega⟩

private theorem bytes_from_iv_high (m : Arm64.Memory) (p : Addr) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, m.read8 (p + BitVec.ofNat 64 i.val) = iv[i].toBitVec) (i : Fin 4) :
    (m.read32 (p + 8#64)).extractLsb' (8 * i.val) 8 = iv[8 + i.val].toBitVec := by
  rw [read32_byte, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact encoded ⟨8 + i.val, by have := i.isLt; omega⟩

theorem iv_words (m : Arm64.Memory) (p : Addr) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, m.read8 (p + BitVec.ofNat 64 i.val) = iv[i].toBitVec)
    (i : Fin 16) :
    ((if i.val < 8 then (m.read64 p).extractLsb' (8 * i.val) 8
      else if i.val < 12 then (m.read32 (p + 8#64)).extractLsb' (8 * (i.val - 8)) 8
      else (0x01000000#32).extractLsb' (8 * (i.val - 12)) 8) : BitVec 8) = (gcmJ0 iv)[i.val].toBitVec := by
  have bound := i.isLt
  by_cases lo : i.val < 8
  · rw [if_pos lo, gcmJ0, Vector.getElem_append_left (by omega : i.val < 12)]
    exact bytes_from_iv_low m p iv encoded ⟨i.val, lo⟩
  · by_cases hi : i.val < 12
    · rw [if_neg lo, if_pos hi, gcmJ0, Vector.getElem_append_left hi]
      have index : 8 + (i.val - 8) = i.val := by omega
      have octet := bytes_from_iv_high m p iv encoded ⟨i.val - 8, by omega⟩
      simpa only [index] using octet
    · rw [if_neg lo, if_neg hi, gcmJ0, Vector.getElem_append_right bound (by omega : 12 ≤ i.val)]
      let j := i.val - 12
      have valid : j < 4 := by dsimp [j]; omega
      change (0x01000000#32).extractLsb' (8 * j) 8 = (#v[0, 0, 0, 1] : Vector UInt8 4)[j].toBitVec
      interval_cases j <;> rfl

end Crypto.AES128GCMAE.ARM64
