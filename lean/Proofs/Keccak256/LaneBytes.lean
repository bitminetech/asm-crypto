import Proofs.Keccak256.BlockWords
import Proofs.Keccak256.WordFrame
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedExit

namespace Crypto.Keccak256

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.HMACSHA256.ARM64 (read64_byte writeWords writeWords_byte)
open Crypto.ARM64.Imported (memoryBytes32)

private theorem littleEndian (a b c d e f g h : BitVec 8) :
    a.setWidth 64 ||| b.setWidth 64 <<< 8 ||| c.setWidth 64 <<< 16 ||| d.setWidth 64 <<< 24 |||
      e.setWidth 64 <<< 32 ||| f.setWidth 64 <<< 40 ||| g.setWidth 64 <<< 48 ||| h.setWidth 64 <<< 56 =
      h ++ g ++ f ++ e ++ d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  interval_cases i <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append] <;>
    simp (config := { decide := true }) [BitVec.getLsbD_of_ge]

theorem laneAt_bits (bytes : ByteArray) (start : Nat) :
    (Internal.laneAt bytes start).toBitVec =
      (byteAtOrZero bytes (start + 7)).toBitVec ++ (byteAtOrZero bytes (start + 6)).toBitVec ++
      (byteAtOrZero bytes (start + 5)).toBitVec ++ (byteAtOrZero bytes (start + 4)).toBitVec ++
      (byteAtOrZero bytes (start + 3)).toBitVec ++ (byteAtOrZero bytes (start + 2)).toBitVec ++
      (byteAtOrZero bytes (start + 1)).toBitVec ++ (byteAtOrZero bytes start).toBitVec := by
  simp only [Internal.laneAt, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64]
  exact littleEndian _ _ _ _ _ _ _ _

theorem read_laneAt {memory : Arm64.Memory} {base : Address} {bytes : ByteArray} {start : Nat}
    (loaded : ∀ k : Fin 8, memory.read8 (base + BitVec.ofNat 64 k.val) =
      (byteAtOrZero bytes (start + k.val)).toBitVec) :
    memory.read64 base = (Internal.laneAt bytes start).toBitVec := by
  rw [laneAt_bits]
  have a : memory.read8 (base + 0#64) = (byteAtOrZero bytes start).toBitVec := loaded 0
  have b : memory.read8 (base + 1#64) = (byteAtOrZero bytes (start + 1)).toBitVec := loaded 1
  have c : memory.read8 (base + 2#64) = (byteAtOrZero bytes (start + 2)).toBitVec := loaded 2
  have d : memory.read8 (base + 3#64) = (byteAtOrZero bytes (start + 3)).toBitVec := loaded 3
  have e : memory.read8 (base + 4#64) = (byteAtOrZero bytes (start + 4)).toBitVec := loaded 4
  have f : memory.read8 (base + 5#64) = (byteAtOrZero bytes (start + 5)).toBitVec := loaded 5
  have g : memory.read8 (base + 6#64) = (byteAtOrZero bytes (start + 6)).toBitVec := loaded 6
  have h : memory.read8 (base + 7#64) = (byteAtOrZero bytes (start + 7)).toBitVec := loaded 7
  simp only [Arm64.Memory.read64, a, b, c, d, e, f, g, h]

private theorem shifted_byte (value : BitVec 8) {i j : Nat} (atWord : i < 8) (used : j < 8) :
    ((value.setWidth 64) <<< (8 * j)).extractLsb' (8 * i) 8 =
      if i = j then value else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k inside
  have within : 8 * i + k < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    inside, within, decide_true, Bool.true_and]
  by_cases same : i = j
  · subst j
    simp [show ¬8 * i + k < 8 * i by omega, show 8 * i + k - 8 * i = k by omega, show k < 64 by omega]
  · rcases Nat.lt_or_gt_of_ne same with smaller | larger
    · simp [same, show 8 * i + k < 8 * j by omega]
    · simp [same, BitVec.getLsbD_of_ge _ _ (show 8 ≤ 8 * i + k - 8 * j by omega)]

theorem paddingLane_byte (position lane : Nat) (value : UInt8) (byte : Fin 8) :
    (paddingLane position lane value).toBitVec.extractLsb' (8 * byte.val) 8 =
      if 8 * lane + byte.val = position then value.toBitVec else 0#8 := by
  have inside := byte.isLt
  by_cases same : lane = position / 8
  · simp only [paddingLane, if_pos same, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
    have count : (((8 * (position % 8)).toUInt64 % 64).toBitVec).toNat = 8 * (position % 8) := by
      simp
      omega
    change (value.toBitVec.setWidth 64 <<< (((8 * (position % 8)).toUInt64 % 64).toBitVec).toNat).extractLsb'
      (8 * byte.val) 8 = _
    rw [count, shifted_byte _ inside (Nat.mod_lt _ (by decide))]
    by_cases atPosition : 8 * lane + byte.val = position
    · rw [if_pos (show byte.val = position % 8 by omega), if_pos atPosition]
    · rw [if_neg (show byte.val ≠ position % 8 by omega), if_neg atPosition]
  · have different : 8 * lane + byte.val ≠ position := by omega
    simp [paddingLane, same, different]

theorem finalLane_bits (memory : Arm64.Memory) (base : Address) (message : ByteArray) (lane : Nat)
    (bytes : ∀ k : Fin 8, memory.read8 (base + BitVec.ofNat 64 k.val) =
      (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + 8 * lane + k.val)).toBitVec ^^^
      (if 8 * lane + k.val = message.size % RATE_256 then 1#8 else 0#8) ^^^
      (if 8 * lane + k.val = RATE_256 - 1 then 0x80#8 else 0#8)) :
    memory.read64 base = (finalLane message lane).toBitVec := by
  let byteAt (p : Address) := byteAtOrZero message (RATE_256 * (message.size / RATE_256) +
    8 * lane + (p - base).toNat)
  let bare : Arm64.Memory := ⟨fun p => some (none, (byteAt p).toBitVec)⟩
  have byteAtBase (k : Fin 8) : bare.read8 (base + BitVec.ofNat 64 k.val) =
      (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + 8 * lane + k.val)).toBitVec := by
    change (byteAt (base + BitVec.ofNat 64 k.val)).toBitVec = _
    unfold byteAt
    rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega : k.val < 2^64)]
  have word : bare.read64 base =
      (Internal.laneAt message (RATE_256 * (message.size / RATE_256) + 8 * lane)).toBitVec := by
    exact read_laneAt byteAtBase
  apply BitVec.eq_of_getLsbD_eq
  intro n bound
  let k : Fin 8 := ⟨n / 8, by omega⟩
  have octet :
      (memory.read64 base).extractLsb' (8 * k.val) 8 =
      ((finalLane message lane).toBitVec).extractLsb' (8 * k.val) 8 := by
    rw [read64_byte, bytes k]
    simp only [finalLane, UInt64.toBitVec_xor, BitVec.extractLsb'_xor, paddingLane_byte,
      ← word, read64_byte, byteAtBase]
    rfl
  have bit := congrArg (fun value : BitVec 8 => value.getLsbD (n % 8)) octet
  simpa only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and, show 8 * k.val + n % 8 = n by dsimp [k]; omega] using bit

private theorem squeeze_byte (state : State) (i : Fin 32) :
    (Internal.squeeze256 state)[i.val].toBitVec =
      (stateLane state (i.val / 8)).toBitVec.extractLsb' (8 * (i.val % 8)) 8 := by
  obtain ⟨index, bound⟩ := i
  interval_cases index <;>
    simp (config := { decide := true }) only [Fin.val_mk, Internal.squeeze256, Internal.squeezeLanes256, Lanes4.bytes,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      stateLane, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      BitVec.setWidth_ushiftRight_eq_extractLsb] <;> rfl

theorem write_squeezed (m : Arm64.Memory) (base : Address) (state : State) :
    memoryBytes32 (writeWords m base (fun i => (stateLane state i).toBitVec) 4) base =
      (Internal.squeeze256 state).map UInt8.toBitVec := by
  apply Vector.ext
  intro i inside
  let k : Fin 8 := ⟨i % 8, by omega⟩
  have stored := writeWords_byte m base (fun lane => (stateLane state lane).toBitVec)
    4 (i / 8) k (by omega) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + k.val = i by dsimp [k]; omega] at stored
  rw [memoryBytes32, Vector.getElem_ofFn]
  have mapped := Vector.getElem_map (xs := Internal.squeeze256 state) UInt8.toBitVec
    (show i < DIGEST_LEN_256 from inside)
  exact stored.trans ((squeeze_byte state ⟨i, inside⟩).symm.trans mapped.symm)

end Crypto.Keccak256
