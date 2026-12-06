import Proofs.AES128GCMAE.ARMByteLayout
import EthLib.Cryptography.Proofs.Aes.Ctr

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (read8_write8)
open Crypto.Reference (GcmIv gcmJ0)
open EthLib.Base.ByteOrder (ofBE ofBE_append)
open EthLib.Cryptography.Aes (Block inc blockToNat blockToNat_injective blockToNat_repeat_inc)

def initialDataCounter (iv : GcmIv) : Block := iv ++ (#v[0, 0, 0, 2] : Vector UInt8 4)

private theorem j0_value (iv : GcmIv) : blockToNat (gcmJ0 iv) = ofBE iv.toList * 2 ^ 32 + 1 := by
  change ofBE (gcmJ0 iv).toList = _
  rw [gcmJ0, Vector.toList_append, ofBE_append]
  rfl

private theorem initial_counter_value (iv : GcmIv) : blockToNat (initialDataCounter iv) = ofBE iv.toList * 2 ^ 32 + 2 := by
  change ofBE (initialDataCounter iv).toList = _
  rw [initialDataCounter, Vector.toList_append, ofBE_append]
  rfl

theorem initial_counter_reference (iv : GcmIv) : initialDataCounter iv = inc 32 (gcmJ0 iv) := by
  apply blockToNat_injective
  have increment := blockToNat_repeat_inc (m := 32) (by decide) (gcmJ0 iv) 1
  change blockToNat (inc 32 (gcmJ0 iv)) = _ at increment
  rw [initial_counter_value, increment, j0_value]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3600000 in
theorem stored_triplet_byte (m : Arm64.Memory) (p : Addr) (first : BitVec 64) (middle last : BitVec 32)
    (i : Fin 16) :
    let stored := ((m.write64 p first).write32 (p + 8#64) middle).write32 (p + 12#64) last
    stored.read8 (p + BitVec.ofNat 64 i.val) =
      if i.val < 8 then first.extractLsb' (8 * i.val) 8
      else if i.val < 12 then middle.extractLsb' (8 * (i.val - 8)) 8
      else last.extractLsb' (8 * (i.val - 12)) 8 := by
  fin_cases i <;>
    simp (config := {decide := true}) [Memory.write64, Memory.write32, read8_write8, BitVec.add_assoc, BitVec.reduceAdd]

theorem counter_words (m : Arm64.Memory) (p : Addr) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, m.read8 (p + BitVec.ofNat 64 i.val) = iv[i].toBitVec)
    (i : Fin 16) :
    ((if i.val < 8 then (m.read64 p).extractLsb' (8 * i.val) 8
      else if i.val < 12 then (m.read32 (p + 8#64)).extractLsb' (8 * (i.val - 8)) 8
      else (0x02000000#32).extractLsb' (8 * (i.val - 12)) 8) : BitVec 8) = (initialDataCounter iv)[i.val].toBitVec := by
  have bound := i.isLt
  by_cases high : i.val < 12
  · have previous := iv_words m p iv encoded i
    rw [gcmJ0, Vector.getElem_append_left high, if_pos high] at previous
    rw [initialDataCounter, Vector.getElem_append_left high, if_pos high]
    exact previous
  · rw [initialDataCounter, Vector.getElem_append_right bound (by omega : 12 ≤ i.val),
      if_neg (by omega : ¬i.val < 8), if_neg high]
    let j := i.val - 12
    have hj : j < 4 := by dsimp [j]; omega
    change (0x02000000#32).extractLsb' (8 * j) 8 = (#v[0, 0, 0, 2] : Vector UInt8 4)[j].toBitVec
    interval_cases j <;> rfl


end Crypto.AES128GCMAE.ARM64
