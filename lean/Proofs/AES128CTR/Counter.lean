import Reference.AES128CTR

namespace Crypto.AES128CTR

set_option maxRecDepth 8192

open Crypto.Reference (CTRIncrement)
open EthLib.Cryptography.Aes (Block blockOfNat blockToNat inc)

structure CounterWords where
  high : BitVec 64
  low : BitVec 64

def CounterWords.value (counter : CounterWords) : Nat :=
  counter.high.toNat * 2 ^ 64 + counter.low.toNat

def CounterWords.block (counter : CounterWords) : Block := blockOfNat counter.value

/-- The three native carry sequences have the same split at bit 64. The
low-32 mode leaves the high three quarters of the counter alone. -/
def CounterWords.advance (counter : CounterWords) : CTRIncrement → CounterWords
  | .full =>
    let low := counter.low + 1
    ⟨counter.high + if low = 0 then 1 else 0, low⟩
  | .low32 =>
    ⟨counter.high, counter.low.extractLsb' 32 32 ++ (counter.low.extractLsb' 0 32 + 1)⟩

theorem CounterWords.value_lt (counter : CounterWords) : counter.value < 2 ^ 128 := by
  have high := counter.high.isLt
  have low := counter.low.isLt
  unfold value
  omega

theorem CounterWords.value_of_block (counter : CounterWords) : blockToNat counter.block = counter.value :=
  EthLib.Cryptography.Aes.blockToNat_blockOfNat counter.value_lt

theorem counterCarry (low : BitVec 64) : low + 1#64 = 0#64 ↔ 2 ^ 64 ≤ low.toNat + 1 := by
  have bounded := low.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_add]
  change (low.toNat + 1) % 2 ^ 64 = 0 ↔ _
  omega

theorem counterJoin (word : BitVec 64) (low : BitVec 32) :
    (word >>> (32 : Nat) <<< (32 : Nat)) ||| low.zeroExtend 64 = word.extractLsb' 32 32 ++ low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append (x := word.extractLsb' 32 32) (y := low)]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases bottom : i < 32
  · simp [hi, bottom]
  · have inside : i - 32 < 32 := by omega
    have noLowBit : low.getLsbD i = false := by apply BitVec.getLsbD_of_ge; omega
    simp [hi, bottom, inside, noLowBit]

private theorem addCarry (base high low : Nat) (pos : 0 < base)
    (highFits : high < base) (lowFits : low < base) :
    (high + (if low + 1 = base then 1 else 0)) % base * base + (low + 1) % base =
      (high * base + low + 1) % (base * base) := by
  by_cases wrap : low + 1 = base
  · rw [if_pos wrap, wrap, Nat.mod_self, Nat.add_zero, Nat.add_assoc, wrap, ← Nat.succ_mul]
    change (high + 1) % base * base = (high + 1) * base % (base * base)
    by_cases overflow : high + 1 = base
    · rw [overflow, Nat.mod_self, Nat.zero_mul, Nat.mod_self]
    · have fits : high + 1 < base := by omega
      rw [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right fits pos)]
  · have next : low + 1 < base := by omega
    have composed : high * base + (low + 1) < base * base := by
      calc
        high * base + (low + 1) < high * base + base := Nat.add_lt_add_left next _
        _ = (high + 1) * base := (Nat.succ_mul high base).symm
        _ ≤ base * base := Nat.mul_le_mul_right _ (by omega)
    simp only [if_neg wrap, Nat.add_zero, Nat.mod_eq_of_lt highFits, Nat.mod_eq_of_lt next,
      Nat.add_assoc, Nat.mod_eq_of_lt composed]

theorem CounterWords.advance_full (counter : CounterWords) :
    (counter.advance .full).value = (counter.value + 1) % 2 ^ 128 := by
  have full : 2 ^ 64 * 2 ^ 64 = (2 : Nat) ^ 128 := by decide
  have lowFits := counter.low.isLt
  have lowSum : (counter.low + 1).toNat = (counter.low.toNat + 1) % 2 ^ 64 := rfl
  have carry : counter.low + 1 = 0 ↔ counter.low.toNat + 1 = 2 ^ 64 := by
    rw [← BitVec.toNat_inj, lowSum]
    change (counter.low.toNat + 1) % 2 ^ 64 = 0 ↔ _
    omega
  have highSum : (counter.high + (if counter.low + 1 = 0 then 1 else 0)).toNat =
      (counter.high.toNat + if counter.low.toNat + 1 = 2 ^ 64 then 1 else 0) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    by_cases wrap : counter.low + 1 = 0
    · rw [if_pos wrap, if_pos (carry.mp wrap)]
      rfl
    · rw [if_neg wrap, if_neg (fun h => wrap (carry.mpr h))]
      rfl
  change (counter.high + (if counter.low + 1 = 0 then 1 else 0)).toNat * 2 ^ 64 +
    (counter.low + 1).toNat = _
  rw [highSum, lowSum]
  exact full ▸ addCarry (2 ^ 64) counter.high.toNat counter.low.toNat (by decide) counter.high.isLt lowFits

theorem CounterWords.advance_low32 (counter : CounterWords) :
    (counter.advance .low32).value =
      counter.value / 2 ^ 32 * 2 ^ 32 + (counter.value % 2 ^ 32 + 1) % 2 ^ 32 := by
  let upper := counter.low.extractLsb' 32 32
  let lower := counter.low.extractLsb' 0 32 + 1
  change counter.high.toNat * 2 ^ 64 + (upper ++ lower).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lower.isLt]
  have upperValue : upper.toNat = counter.low.toNat / 2 ^ 32 := by
    change (counter.low.toNat >>> 32) % 2 ^ 32 = _
    have bound := counter.low.isLt
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have lowerValue : lower.toNat = (counter.low.toNat % 2 ^ 32 + 1) % 2 ^ 32 := rfl
  rw [Nat.shiftLeft_eq, upperValue, lowerValue]
  unfold value
  omega

theorem CounterWords.advance_block (counter : CounterWords) (mode : CTRIncrement) :
    (counter.advance mode).block = inc mode.width counter.block := by
  apply EthLib.Cryptography.Aes.blockToNat_injective
  rw [CounterWords.value_of_block]
  have width : mode.width ≤ 128 := by cases mode <;> decide
  have step := EthLib.Cryptography.Aes.blockToNat_repeat_inc width counter.block 1
  change blockToNat (inc mode.width counter.block) = _ at step
  rw [CounterWords.value_of_block] at step
  rw [step]
  cases mode
  · change (counter.advance .full).value =
      counter.value / 2 ^ 128 * 2 ^ 128 + (counter.value % 2 ^ 128 + 1) % 2 ^ 128
    rw [Nat.div_eq_of_lt counter.value_lt, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt counter.value_lt, counter.advance_full]
  · exact counter.advance_low32

theorem CounterWords.repeat_block (counter : CounterWords) (mode : CTRIncrement) (n : Nat) :
    (Nat.repeat (fun c => CounterWords.advance c mode) n counter).block =
      Nat.repeat (inc mode.width) n counter.block := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat, CounterWords.advance_block, ih]
    rfl

end Crypto.AES128CTR
