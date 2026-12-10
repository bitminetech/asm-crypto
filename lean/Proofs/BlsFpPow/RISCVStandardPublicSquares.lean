import Proofs.BlsFpPow.RISCVStandardPublicProduct
import Proofs.BlsFpPow.RISCVStandardFourSquares

namespace Crypto.BlsFpPow.RISCV64.Standard
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (execute)

set_option maxRecDepth 16500 in
theorem square_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU} (j : SquareSite)
    (power : Nat) (left : ActiveAccumulator a s (squareInput j) power) (right : ActiveAccumulator b t (squareInput j) power)
    (pcS : s.pc = base + BitVec.ofNat 64 (squareOffset j)) (pcT : t.pc = base + BitVec.ofNat 64 (squareOffset j))
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ events, events.length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 4 ∧
      Native base s events (squared base j s) ∧ Native base t events (squared base j t) ∧
      ActiveAccumulator a (squared base j s) (squareOutput j) (power * 2) ∧
      ActiveAccumulator b (squared base j t) (squareOutput j) (power * 2) ∧
      (squared base j s).pc = base + BitVec.ofNat 64 (squareOffset j + 10) ∧
      (squared base j t).pc = base + BitVec.ofNat 64 (squareOffset j + 10) ∧
      (squared base j s).reg 19#5 = s.reg 19#5 ∧ (squared base j t).reg 19#5 = t.reg 19#5 := by
  have ms := square_pointers j s
  have mt := square_pointers j t
  have ⟨inS, outS⟩ := square_slot a s j left.frame.work.stack
  have ⟨inT, outT⟩ := square_slot b t j right.frame.work.stack
  have ne : squareOutput j ≠ squareInput j := by fin_cases j <;> decide
  have fS := left.frame.pure ms.stack ms.output ms.exponent ms.memory
  have fT := right.frame.pure mt.stack mt.output mt.exponent mt.memory
  have argsS : ProductOperands a (squareCall j) (execute (squareArgs j) s) (squareOutput j) (squareInput j) (squareInput j) :=
    ⟨fS.work, ms.dest.trans outS, ms.left.trans inS, ms.right.trans inS, ne, ne⟩
  have argsT : ProductOperands b (squareCall j) (execute (squareArgs j) t) (squareOutput j) (squareInput j) (squareInput j) :=
    ⟨fT.work, mt.dest.trans outT, mt.left.trans inT, mt.right.trans inT, ne, ne⟩
  have edgeS : (execute (squareArgs j) s).pc = callAddress base (squareCall j) := by
    rw [ms.pc, pcS, BitVec.add_assoc, ← BitVec.ofNat_add, (accumulator_layout.2.2.2.2 j).2.1]; rfl
  have edgeT : (execute (squareArgs j) t).pc = callAddress base (squareCall j) := by
    rw [mt.pc, pcT, BitVec.add_assoc, ← BitVec.ofNat_add, (accumulator_layout.2.2.2.2 j).2.1]; rfl
  have trace := (fetch_linear_public (squareArgs j) (pcS.trans pcT.symm) (square_linear j)).1
  have child := call_public pub (squareCall j) argsS argsT edgeS edgeT
  obtain ⟨runS, resS, nextS, idxS⟩ := square_exact a j power left pcS imagesS
  obtain ⟨runT, resT, nextT, idxT⟩ := square_exact b j power right pcT imagesT
  have same : observations (squareArgs j) s ++ productEvents base (squareCall j) (execute (squareArgs j) s) =
      observations (squareArgs j) t ++ productEvents base (squareCall j) (execute (squareArgs j) t) := by rw [trace, child]
  refine ⟨_, ?_, runS, same.symm ▸ runT, resS, resT, nextS, nextT, idxS, idxT⟩
  rw [List.length_append, observations_count, product_count]
  have count : (squareArgs j).length = 3 := by fin_cases j <;> rfl
  rw [count]; omega

set_option maxRecDepth 17000 in
theorem square_prefix_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (power : Nat) (left : ActiveAccumulator a s 0 power) (right : ActiveAccumulator b t 0 power)
    (pcS : s.pc = base + 272#64) (pcT : t.pc = base + 272#64) (imagesS : Images base s) (imagesT : Images base t)
    (n : Nat) (bound : n ≤ 4) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 4) ∧
      Native base s events (squares base s n) ∧ Native base t events (squares base t n) ∧
      ActiveAccumulator a (squares base s n) (activeSlot n) (power * 2 ^ n) ∧
      ActiveAccumulator b (squares base t n) (activeSlot n) (power * 2 ^ n) ∧
      (squares base s n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base t n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base s n).reg 19#5 = s.reg 19#5 ∧ (squares base t n).reg 19#5 = t.reg 19#5 := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, .done _, by simpa [activeSlot] using left, by simpa [activeSlot] using right, pcS, pcT, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨_, count, pathS, pathT, accS, accT, readyS, readyT, indexS, indexT⟩ := ih (by omega)
    let j : SquareSite := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
    have less : n < 4 := by omega
    have input : squareInput j = activeSlot n := by
      change (if (n % 4) % 2 = 0 then (0 : Slot) else 1) = (if n % 2 = 0 then 0 else 1)
      rw [Nat.mod_eq_of_lt less]
    have output : squareOutput j = activeSlot (n + 1) := by
      change (if (n % 4) % 2 = 0 then (1 : Slot) else 0) = (if (n + 1) % 2 = 0 then 0 else 1)
      rw [Nat.mod_eq_of_lt less]
      interval_cases n <;> rfl
    have offset : squareOffset j = 272 + 10 * n := by
      change 272 + 10 * (n % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : n < 4)]
    obtain ⟨_, size, nextS, nextT, resS, resT, pcS', pcT', idxS', idxT'⟩ :=
      square_public pub j (power * 2 ^ n) (input.symm ▸ accS) (input.symm ▸ accT) (by rw [offset]; exact readyS) (by rw [offset]; exact readyT)
        (pathS.keep_images imagesS) (pathT.keep_images imagesT)
    have following : 272 + 10 * (n + 1) = squareOffset j + 10 := by rw [offset]; omega
    refine ⟨_, ?_, pathS.append nextS, pathT.append nextT, ?_, ?_, ?_, ?_, idxS'.trans indexS, idxT'.trans indexT⟩
    · rw [List.length_append, count, size, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc]; exact output ▸ resS
    · rw [Nat.pow_succ, ← Nat.mul_assoc]; exact output ▸ resT
    · rw [following]; exact pcS'
    · rw [following]; exact pcT'

end Crypto.BlsFpPow.RISCV64.Standard
