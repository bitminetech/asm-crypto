import Proofs.BlsFpPow.X86StandardPublicRoundProduct

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem squares_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 430#64) (pcT : t.rip = base + 430#64)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t)
    (k : Nat) (bound : k ≤ 4) :
    ∃ events, events.length = k * (Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 4) ∧
      Native false base a.authority s events (squares base s k) ∧ Native false base b.authority t events (squares base t k) ∧
      ActiveAccumulator a (squares base s k) (activeSlot k) (power * 2 ^ k) ∧
      ActiveAccumulator b (squares base t k) (activeSlot k) (power * 2 ^ k) ∧
      (squares base s k).rip = base + BitVec.ofNat 64 (430 + 17 * k) ∧
      (squares base t k).rip = base + BitVec.ofNat 64 (430 + 17 * k) ∧
      (squares base s k).regs.get .r12 = s.regs.get .r12 ∧ (squares base t k).regs.get .r12 = t.regs.get .r12 := by
  induction k with
  | zero =>
    exact ⟨[], rfl, .done false base a.authority s, .done false base b.authority t, by simpa [activeSlot] using left.active, by simpa [activeSlot] using right.active, pcS, pcT, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨_, count, runS, runT, accS, accT, atS, atT, idxS, idxT⟩ := ih (by omega)
    let j : SquareSite := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    have offset : squareOffset j = 430 + 17 * k := by
      change 430 + 17 * (k % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : k < 4)]
    have small : k < 4 := by omega
    have reduced : k % 4 = k := Nat.mod_eq_of_lt small
    have source : squareSource j = activeSlot k := by simp [squareSource, activeSlot, j, reduced]
    have dest : squareDest j = activeSlot (k + 1) := by
      dsimp [j]
      interval_cases k <;> decide
    obtain ⟨nextS, nextT, valS, valT, pcS', pcT', countS, countT⟩ := square_public same j (power * 2 ^ k)
      (by rw [source]; exact accS) (by rw [source]; exact accT) (by rw [offset]; exact atS) (by rw [offset]; exact atT)
      (runS.keeps_code a.wrapperRights codeS) (runT.keeps_code b.wrapperRights codeT)
      (runS.keeps_code a.productRights childS) (runT.keeps_code b.productRights childT)
    have nextOffset : 430 + 17 * (k + 1) = squareOffset j + 17 := by rw [offset]; omega
    refine ⟨_, ?_, runS.append nextS, runT.append nextT, ?_, ?_, ?_, ?_, countS.trans idxS, countT.trans idxT⟩
    · rw [List.length_append, count, square_count, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc, ← dest]
      exact valS
    · rw [Nat.pow_succ, ← Nat.mul_assoc, ← dest]
      exact valT
    · rw [nextOffset]
      exact pcS'
    · rw [nextOffset]
      exact pcT'

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
