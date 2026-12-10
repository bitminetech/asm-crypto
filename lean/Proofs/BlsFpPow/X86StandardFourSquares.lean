import Proofs.BlsFpPow.X86StandardSquare

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall
open X86
open Crypto.X86_64.FieldReplay (loaded)

def squares (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => s
  | k + 1 => squared base ⟨k % 4, Nat.mod_lt _ (by decide)⟩ (squares base s k)

def activeSlot (k : Nat) : Slot := if k % 2 = 0 then 0 else 1

theorem square_prefix {base : Val} (c : Invocation false base) {s : Cpu} (power : Nat)
    (start : Accumulator c s power) (pc : s.rip = base + 430#64)
    (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (k : Nat) (bound : k ≤ 4) :
    ∃ events, Native false base c.authority s events (squares base s k) ∧
      ActiveAccumulator c (squares base s k) (activeSlot k) (power * 2 ^ k) ∧
      (squares base s k).rip = base + BitVec.ofNat 64 (430 + 17 * k) ∧
      (squares base s k).regs.get .r12 = s.regs.get .r12 := by
  induction k with
  | zero => simpa [squares, activeSlot] using
      (show ∃ events, Native false base c.authority s events s ∧ ActiveAccumulator c s 0 power ∧
        s.rip = base + 430#64 ∧ s.regs.get .r12 = s.regs.get .r12 from ⟨[], .done false base c.authority s, start.active, pc, rfl⟩)
  | succ k ih =>
    obtain ⟨_, before, prior, atSquare, index⟩ := ih (by omega)
    let j : SquareSite := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    have small : k < 4 := by omega
    have reduced : k % 4 = k := Nat.mod_eq_of_lt small
    have position : squareOffset j = 430 + 17 * k := by simp [squareOffset, j, reduced]
    have source : squareSource j = activeSlot k := by simp [squareSource, activeSlot, j, reduced]
    have dest : squareDest j = activeSlot (k + 1) := by
      dsimp [j]
      interval_cases k <;> decide
    obtain ⟨next, acc, atNext, count, _, _, _⟩ := accumulator_square_exact c j (power * 2 ^ k)
      (by rw [source]; exact prior) (by rw [position]; exact atSquare)
      (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
    refine ⟨_, before.append next, ?_, ?_, count.trans index⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc, ← dest]
      exact acc
    · have offset : 430 + 17 * (k + 1) = squareOffset j + 17 := by rw [position]; omega
      rw [offset]
      exact atNext

end Crypto.BlsFpPow.X86_64.Standard.StandardCall

