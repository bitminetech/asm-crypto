import Proofs.BlsFpPow.X86PublicRoundProduct

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem squares_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 426#64) (pcT : t.rip = base + 426#64)
    (codeS : loaded x86Instructions base s) (codeT : loaded x86Instructions base t)
    (childS : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (childT : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) t)
    (k : Nat) (bound : k ≤ 4) :
    ∃ events, events.length = k * (Crypto.BlsFpMul.X86_64.code.length + 4) ∧
      Native base a.authority s events (squares base s k) ∧ Native base b.authority t events (squares base t k) ∧
      Accumulator a (squares base s k) (power * 2 ^ k) ∧
      Accumulator b (squares base t k) (power * 2 ^ k) ∧
      (squares base s k).rip = base + BitVec.ofNat 64 (426 + 17 * k) ∧
      (squares base t k).rip = base + BitVec.ofNat 64 (426 + 17 * k) ∧
      (squares base s k).regs.get .r12 = s.regs.get .r12 ∧ (squares base t k).regs.get .r12 = t.regs.get .r12 := by
  induction k with
  | zero =>
    exact ⟨[], rfl, .done _, .done _, by simpa using left, by simpa using right, pcS, pcT, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨_, count, runS, runT, accS, accT, atS, atT, idxS, idxT⟩ := ih (by omega)
    let j : SquareSite := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    have offset : squareOffset j = 426 + 17 * k := by
      change 426 + 17 * (k % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : k < 4)]
    obtain ⟨nextS, nextT, valS, valT, pcS', pcT', countS, countT⟩ := square_public same j (power * 2 ^ k)
      accS accT (by rw [offset]; exact atS) (by rw [offset]; exact atT)
      (runS.keeps_code a.wrapperRights codeS) (runT.keeps_code b.wrapperRights codeT)
      (runS.keeps_code a.productRights childS) (runT.keeps_code b.productRights childT)
    have nextOffset : 426 + 17 * (k + 1) = squareOffset j + 17 := by rw [offset]; omega
    refine ⟨_, ?_, runS.append nextS, runT.append nextT, ?_, ?_, ?_, ?_, countS.trans idxS, countT.trans idxT⟩
    · rw [List.length_append, count, square_count, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact valS
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact valT
    · rw [nextOffset]
      exact pcS'
    · rw [nextOffset]
      exact pcT'

end Crypto.BlsFpPow.X86_64
