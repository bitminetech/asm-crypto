import Proofs.KzgBitReversal.ARM64ExchangeLoop
import Proofs.KzgBitReversal.ARM64Memory

namespace Crypto.KzgBitReversal.ARM64

private theorem next_pair (base : Word) (rowStart start : Nat) :
    (base + BitVec.ofNat 64 (rowStart + start)) + 16 =
      base + BitVec.ofNat 64 (rowStart + (start + 16)) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem exchange_memory_byte {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (i j : Index bits) (different : i ≠ j)
    (n start : Nat) (inside : start + 16 * n ≤ stride) (row : Index bits) (byte : Fin stride) :
    (exchangeMemory n m (base + BitVec.ofNat 64 (i.val * stride + start))
      (base + BitVec.ofNat 64 (j.val * stride + start))).read8 (address base row byte) =
      if start ≤ byte.val ∧ byte.val < start + 16 * n then
        if row = i then m.read8 (address base j byte)
        else if row = j then m.read8 (address base i byte)
        else m.read8 (address base row byte)
      else m.read8 (address base row byte) := by
  induction n generalizing start m row with
  | zero =>
    have impossible : ¬(start ≤ byte.val ∧ byte.val < start + 16 * 0) := by omega
    simp [exchangeMemory, impossible]
  | succ n ih =>
    rw [exchangeMemory, next_pair, next_pair, ih _ _ (by omega)]
    have head (target : Index bits) :=
      exchange_pair_byte base m fits i j different start (by omega) target byte
    by_cases inTail : start + 16 ≤ byte.val ∧ byte.val < start + 16 + 16 * n
    · have insideAll : start ≤ byte.val ∧ byte.val < start + 16 * (n + 1) := by omega
      have outsideHead : ¬(start ≤ byte.val ∧ byte.val < start + 16) := by omega
      simp only [if_pos inTail, if_pos insideAll, head, if_neg outsideHead]
    · rw [if_neg inTail, head]
      by_cases inHead : start ≤ byte.val ∧ byte.val < start + 16
      · have insideAll : start ≤ byte.val ∧ byte.val < start + 16 * (n + 1) := by omega
        rw [if_pos inHead, if_pos insideAll]
      · have outsideAll : ¬(start ≤ byte.val ∧ byte.val < start + 16 * (n + 1)) := by omega
        rw [if_neg inHead, if_neg outsideAll]

end Crypto.KzgBitReversal.ARM64
