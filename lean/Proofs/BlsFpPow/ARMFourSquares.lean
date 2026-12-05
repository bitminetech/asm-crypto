import Proofs.BlsFpPow.ARMSquare

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem four_squares {base : Word} (c : Invocation base) {s : State} {n : Nat}
    (a : Accumulator c s n) (pc : s.pc = base + 280#64)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out (n * 16) ∧
      out.pc = base + 344#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  obtain ⟨a1, _, first, sq1, pc1, i1⟩ := square_once c .first a pc wrapper multiply
  have next1 : a1.pc = base + BitVec.ofNat 64 SquareSite.second.offset := by
    rw [pc1, pc, BitVec.add_assoc]
    rfl
  obtain ⟨a2, _, second, sq2, pc2, i2⟩ := square_once c .second sq1 next1
    (first.keeps_code wrapper) (first.keeps_code multiply)
  have front := first.append second
  have next2 : a2.pc = base + BitVec.ofNat 64 SquareSite.third.offset := by
    rw [pc2, next1, BitVec.add_assoc]
    rfl
  obtain ⟨a3, _, third, sq3, pc3, i3⟩ := square_once c .third sq2 next2
    (front.keeps_code wrapper) (front.keeps_code multiply)
  have before := front.append third
  have next3 : a3.pc = base + BitVec.ofNat 64 SquareSite.fourth.offset := by
    rw [pc3, next2, BitVec.add_assoc]
    rfl
  obtain ⟨out, _, fourth, sq4, pc4, i4⟩ := square_once c .fourth sq3 next3
    (before.keeps_code wrapper) (before.keeps_code multiply)
  have exponent : Accumulator c out (n * 16) := by
    have count : ((n + n + (n + n)) + (n + n + (n + n))) +
        ((n + n + (n + n)) + (n + n + (n + n))) = n * 16 := by omega
    exact count ▸ sq4
  refine ⟨out, _, before.append fourth, exponent, ?_, i4.trans (i3.trans (i2.trans i1))⟩
  rw [pc4, next3, BitVec.add_assoc]
  rfl

end Crypto.BlsFpPow.ARM64
