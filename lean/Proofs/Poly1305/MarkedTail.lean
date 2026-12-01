import Proofs.Poly1305.MessageMemory

namespace Crypto.Poly1305

theorem messageAt_macTail (before after : Arm64.Memory) (source target : Word) (n : Nat) (short : n < 16)
    (bytes : ∀ i < 16, after.read8 (target + BitVec.ofNat 64 i) =
      if i < n then before.read8 (source + BitVec.ofNat 64 i) else if i = n then 1#8 else 0#8) :
    messageAt after target 16 = macTail (messageAt before source n) := by
  have size : (macTail (messageAt before source n)).size = 16 :=
    macTail_size _ (by simpa using short)
  apply ByteArray.ext
  apply Array.ext
  · change (messageAt after target 16).size = (macTail (messageAt before source n)).size
    rw [messageAt_size, size]
  · intro i hi hj
    change (messageAt after target 16)[i]'hi = (macTail (messageAt before source n))[i]'hj
    have inside : i < 16 := by simpa using hi
    rw [messageAt_get, bytes i inside]
    unfold macTail
    by_cases input : i < n
    · have front : i < (messageAt before source n ++ ⟨#[1]⟩).size := by simp [ByteArray.size_append]; omega
      rw [if_pos input, ByteArray.getElem_append_left front,
        ByteArray.getElem_append_left (by simpa using input), messageAt_get]
    · by_cases marker : i = n
      · subst i
        have front : n < (messageAt before source n ++ ⟨#[1]⟩).size := by simp [ByteArray.size_append]
        have tail : (messageAt before source n).size ≤ n := by simp
        rw [if_neg (Nat.lt_irrefl _), if_pos rfl, ByteArray.getElem_append_left front,
          ByteArray.getElem_append_right tail]
        simp
      · have suffix : (messageAt before source n ++ ⟨#[1]⟩).size ≤ i := by
          simp [ByteArray.size_append]
          omega
        rw [if_neg input, if_neg marker, ByteArray.getElem_append_right suffix]
        simp [zeros]

theorem nativeAbsorb_macTail (r0 r1 h : Nat) (tail : ByteArray) (short : tail.size < 16) :
    nativeAbsorb r0 r1 h (messageChunks (macTail tail)) false =
      foldedStep r0 r1 h (littleEndian (macTail tail)) false := by
  have len := macTail_size tail short
  unfold messageChunks blockValue
  rw [len]
  change nativeAbsorb r0 r1 h [littleEndian ((macTail tail).extract 0 16)] false = _
  simp [nativeAbsorb, ← len]

end Crypto.Poly1305
