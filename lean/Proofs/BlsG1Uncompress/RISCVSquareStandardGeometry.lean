import Proofs.BlsG1Uncompress.RISCVSquareStandardSetup
import Proofs.BlsG1Uncompress.RISCVMulStandardView
import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64.StandardCall (resultRegion leftRegion rightRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

attribute [local irreducible] squareStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem square_standard_geometry (base : Addr) (s : CPU)
    (room : 80 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (stackRegion (squareStandardEntered base s)).Valid ∧
    (resultRegion (squareStandardEntered base s)).Valid ∧
    (leftRegion (squareStandardEntered base s)).Valid ∧
    (rightRegion (squareStandardEntered base s)).Valid ∧
    (stackRegion (squareStandardEntered base s)).Disjoint (resultRegion (squareStandardEntered base s)) ∧
    (stackRegion (squareStandardEntered base s)).Disjoint (leftRegion (squareStandardEntered base s)) ∧
    (stackRegion (squareStandardEntered base s)).Disjoint (rightRegion (squareStandardEntered base s)) ∧
    (resultRegion (squareStandardEntered base s)).Disjoint (leftRegion (squareStandardEntered base s)) ∧
    (resultRegion (squareStandardEntered base s)).Disjoint (rightRegion (squareStandardEntered base s)) := by
  have regs := square_standard_entered base s
  have sp : (squareStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (squareStandardEntered base s).reg 10 = s.reg 2#5 := regs.2.2.2.1
  have b : (squareStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (squareStandardEntered base s).reg 12 = s.reg 2#5 + 144#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 80#64).toNat = (s.reg 2#5).toNat - 80 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 80 room
  dsimp only [stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack, resultRegion, leftRegion, rightRegion,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Disjoint, Crypto.Baseline.Region.Contains]
  simp only [sp, a, b, c, add, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem square_standard_alignment (base : Addr) (s : CPU)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    ((squareStandardEntered base s).reg 2#5).toNat % 16 = 0 ∧
    (leftRegion (squareStandardEntered base s)).base.toNat % 8 = 0 ∧
    (rightRegion (squareStandardEntered base s)).base.toNat % 8 = 0 ∧
    (resultRegion (squareStandardEntered base s)).base.toNat % 8 = 0 := by
  have regs := square_standard_entered base s
  have sp : (squareStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (squareStandardEntered base s).reg 10 = s.reg 2#5 := regs.2.2.2.1
  have b : (squareStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (squareStandardEntered base s).reg 12 = s.reg 2#5 + 144#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  dsimp only [leftRegion, rightRegion, resultRegion]
  simp only [regs.2.2.1, sp, a, b, c, add]
  omega


def squareStandardWorking (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 80#64, 272⟩

theorem square_standard_working (base : Addr) (s : CPU)
    (room : 80 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (squareStandardWorking s).Valid ∧
    (∀ p, (stackRegion (squareStandardEntered base s)).Contains p → (squareStandardWorking s).Contains p) ∧
    (∀ p, (resultRegion (squareStandardEntered base s)).Contains p → (squareStandardWorking s).Contains p) ∧
    (∀ p, (leftRegion (squareStandardEntered base s)).Contains p → (squareStandardWorking s).Contains p) ∧
    (∀ p, (rightRegion (squareStandardEntered base s)).Contains p → (squareStandardWorking s).Contains p) := by
  have regs := square_standard_entered base s
  have sp : (squareStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (squareStandardEntered base s).reg 10 = s.reg 2#5 := regs.2.2.2.1
  have b : (squareStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (squareStandardEntered base s).reg 12 = s.reg 2#5 + 144#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 80#64).toNat = (s.reg 2#5).toNat - 80 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 80 room
  dsimp only [squareStandardWorking, stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack,
    resultRegion, leftRegion, rightRegion, Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Contains]
  simp only [sp, a, b, c, add, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro p hit; omega
  · intro p hit; omega
  · intro p hit; omega
  · intro p hit; omega

end Crypto.BlsG1Uncompress.RISCV64
