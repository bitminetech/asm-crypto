import Proofs.X25519Cswap.Memory

namespace Crypto.X25519Cswap

def exchangePrefix (mem : Arm64.Memory) (a b : Addr) (swap : Bool) : Nat → Arm64.Memory
  | 0 => mem
  | n + 1 => exchangeSlice (exchangePrefix mem a b swap n) (wordOffset a n) (wordOffset b n) 1 swap

theorem exchangePrefix_words (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (n : Nat) (fit : n ≤ 4) (i : Fin 4) :
    (memoryWord (exchangePrefix mem a b swap n) a i.val =
      (if swap && decide (i.val < n) then memoryWord mem b i.val else memoryWord mem a i.val)) ∧
    (memoryWord (exchangePrefix mem a b swap n) b i.val =
      (if swap && decide (i.val < n) then memoryWord mem a i.val else memoryWord mem b i.val)) := by
  induction n with
  | zero => simp [exchangePrefix]
  | succ n ih =>
    obtain ⟨left, right⟩ := ih (by omega)
    simp only [exchangePrefix, exchangeField_left _ layout swap n 1 fit, exchangeField_right _ layout swap n 1 fit]
    rw [left, right]
    by_cases early : i.val < n
    · have unused : ¬(n ≤ i.val ∧ i.val < n + 1) := by omega
      have smaller : i.val < n + 1 := by omega
      simp [early, unused, smaller]
    · by_cases exactSlot : i.val = n
      · have slot : n ≤ i.val ∧ i.val < n + 1 := by omega
        simp [early, slot, exactSlot]
      · have unused : ¬(n ≤ i.val ∧ i.val < n + 1) := by omega
        have oversized : ¬(i.val < n + 1) := by omega
        simp [early, unused, oversized]

theorem exchangePrefix_frame (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (n : Nat) (fit : n ≤ 4) (p : Addr)
    (offA : ¬(fieldRegion a).Contains p) (offB : ¬(fieldRegion b).Contains p) :
    (exchangePrefix mem a b swap n).cells p = mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exchangePrefix, exchangeField_frame _ layout swap n 1 fit _ offA offB]
    exact ih (by omega)

end Crypto.X25519Cswap
