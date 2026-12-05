import Proofs.BlsFpPow.RISCVPublicProduct
import Proofs.BlsFpPow.RISCVRounds

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU)

private theorem zero_slot (s : CPU) : (slot s 0).base = localBase s := by
  rw [slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]

private theorem square_args_pc {base : Addr} {s : CPU} (j : SquareSite)
    (pc : s.pc = base + BitVec.ofNat 64 (squareOffset j)) :
    (execute squareArgs s).pc = callAddress base (squareCall j) := by
  rw [(square_pointers s).pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (accumulator_layout.2.2.2.2 j).2.1]
  rfl

private theorem resume_square {base : Addr} (j : SquareSite) :
    returnAddress base (squareCall j) = base + BitVec.ofNat 64 (squareOffset j + 10) := by
  rw [returnAddress, callAddress, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl,
    ← BitVec.ofNat_add, (accumulator_layout.2.2.2.2 j).2.2]

set_option maxRecDepth 16500 in
theorem square_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU} (j : SquareSite)
    (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.pc = base + BitVec.ofNat 64 (squareOffset j)) (pcT : t.pc = base + BitVec.ofNat 64 (squareOffset j))
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ events, events.length = Crypto.BlsFpMul.RISCV64.code.length + 4 ∧
      Native base s events (squared base j s) ∧ Native base t events (squared base j t) ∧
      Accumulator a (squared base j s) (power * 2) ∧ Accumulator b (squared base j t) (power * 2) ∧
      (squared base j s).pc = base + BitVec.ofNat 64 (squareOffset j + 10) ∧
      (squared base j t).pc = base + BitVec.ofNat 64 (squareOffset j + 10) ∧
      (squared base j s).reg 19#5 = s.reg 19#5 ∧ (squared base j t).reg 19#5 = t.reg 19#5 := by
  have prepS := square_args_path a j pcS imagesS
  have prepT := square_args_path b j pcT imagesT
  have trace := (fetch_linear_public squareArgs (pcS.trans pcT.symm) square_linear).1
  have shared : Serial base t (observations squareArgs s) (execute squareArgs t) := trace.symm ▸ prepT
  have dstS := left.frame.work.stack.trans (zero_slot a.cpu).symm
  have dstT := right.frame.work.stack.trans (zero_slot b.cpu).symm
  obtain ⟨events, count, first, second, resS, resT, nextS, nextT, countS, countT⟩ :=
    accumulator_public pub left right (squareCall j) 0 (square_pointers s) (square_pointers t) dstS dstT
      left.value right.value prepS shared (square_args_pc j pcS) (square_args_pc j pcT) imagesS imagesT
  refine ⟨events, ?_, first, second, by simpa only [Nat.mul_two] using resS, by simpa only [Nat.mul_two] using resT,
    nextS.trans (resume_square j), nextT.trans (resume_square j), countS, countT⟩
  rw [count, observations_count]
  change 3 + (Crypto.BlsFpMul.RISCV64.code.length + 1) = _
  omega

set_option maxRecDepth 17000 in
theorem square_prefix_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.pc = base + 272#64) (pcT : t.pc = base + 272#64) (imagesS : Images base s) (imagesT : Images base t)
    (n : Nat) (bound : n ≤ 4) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.RISCV64.code.length + 4) ∧
      Native base s events (squares base s n) ∧ Native base t events (squares base t n) ∧
      Accumulator a (squares base s n) (power * 2 ^ n) ∧
      Accumulator b (squares base t n) (power * 2 ^ n) ∧
      (squares base s n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base t n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base s n).reg 19#5 = s.reg 19#5 ∧ (squares base t n).reg 19#5 = t.reg 19#5 := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, .done _, by simpa using left, by simpa using right, pcS, pcT, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨_, count, pathS, pathT, accS, accT, readyS, readyT, indexS, indexT⟩ := ih (by omega)
    let j : SquareSite := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
    have offset : squareOffset j = 272 + 10 * n := by
      change 272 + 10 * (n % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : n < 4)]
    obtain ⟨_, size, nextS, nextT, resS, resT, pcS', pcT', idxS', idxT'⟩ :=
      square_public pub j (power * 2 ^ n) accS accT (by rw [offset]; exact readyS) (by rw [offset]; exact readyT)
        (pathS.keep_images imagesS) (pathT.keep_images imagesT)
    have following : 272 + 10 * (n + 1) = squareOffset j + 10 := by rw [offset]; omega
    refine ⟨_, ?_, pathS.append nextS, pathT.append nextT, ?_, ?_, ?_, ?_, idxS'.trans indexS, idxT'.trans indexT⟩
    · rw [List.length_append, count, size, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc]; exact resS
    · rw [Nat.pow_succ, ← Nat.mul_assoc]; exact resT
    · rw [following]; exact pcS'
    · rw [following]; exact pcT'

end Crypto.BlsFpPow.RISCV64
