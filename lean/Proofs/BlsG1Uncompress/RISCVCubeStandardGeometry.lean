import Proofs.BlsG1Uncompress.RISCVCubeStandardSetup
import Proofs.BlsG1Uncompress.RISCVMulStandardView
import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64.StandardCall (resultRegion leftRegion rightRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

attribute [local irreducible] cubeStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem cube_standard_geometry (base : Addr) (s : CPU)
    (room : 80 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (stackRegion (cubeStandardEntered base s)).Valid ∧
    (resultRegion (cubeStandardEntered base s)).Valid ∧
    (leftRegion (cubeStandardEntered base s)).Valid ∧
    (rightRegion (cubeStandardEntered base s)).Valid ∧
    (stackRegion (cubeStandardEntered base s)).Disjoint (resultRegion (cubeStandardEntered base s)) ∧
    (stackRegion (cubeStandardEntered base s)).Disjoint (leftRegion (cubeStandardEntered base s)) ∧
    (stackRegion (cubeStandardEntered base s)).Disjoint (rightRegion (cubeStandardEntered base s)) ∧
    (resultRegion (cubeStandardEntered base s)).Disjoint (leftRegion (cubeStandardEntered base s)) ∧
    (resultRegion (cubeStandardEntered base s)).Disjoint (rightRegion (cubeStandardEntered base s)) := by
  have regs := cube_standard_entered base s
  have sp : (cubeStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (cubeStandardEntered base s).reg 10 = s.reg 2#5 + 144#64 := regs.2.2.2.1
  have b : (cubeStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (cubeStandardEntered base s).reg 12 = s.reg 2#5 + 48#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 80#64).toNat = (s.reg 2#5).toNat - 80 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 80 room
  dsimp only [stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack, resultRegion, leftRegion, rightRegion,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Disjoint, Crypto.Baseline.Region.Contains]
  simp only [sp, a, b, c, add, add48, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cube_standard_alignment (base : Addr) (s : CPU)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    ((cubeStandardEntered base s).reg 2#5).toNat % 16 = 0 ∧
    (leftRegion (cubeStandardEntered base s)).base.toNat % 8 = 0 ∧
    (rightRegion (cubeStandardEntered base s)).base.toNat % 8 = 0 ∧
    (resultRegion (cubeStandardEntered base s)).base.toNat % 8 = 0 := by
  have regs := cube_standard_entered base s
  have sp : (cubeStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (cubeStandardEntered base s).reg 10 = s.reg 2#5 + 144#64 := regs.2.2.2.1
  have b : (cubeStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (cubeStandardEntered base s).reg 12 = s.reg 2#5 + 48#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  dsimp only [leftRegion, rightRegion, resultRegion]
  simp only [regs.2.2.1, sp, a, b, c, add, add48]
  omega


def cubeStandardWorking (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 80#64, 272⟩

theorem cube_standard_working (base : Addr) (s : CPU)
    (room : 80 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (cubeStandardWorking s).Valid ∧
    (∀ p, (stackRegion (cubeStandardEntered base s)).Contains p → (cubeStandardWorking s).Contains p) ∧
    (∀ p, (resultRegion (cubeStandardEntered base s)).Contains p → (cubeStandardWorking s).Contains p) ∧
    (∀ p, (leftRegion (cubeStandardEntered base s)).Contains p → (cubeStandardWorking s).Contains p) ∧
    (∀ p, (rightRegion (cubeStandardEntered base s)).Contains p → (cubeStandardWorking s).Contains p) := by
  have regs := cube_standard_entered base s
  have sp : (cubeStandardEntered base s).reg 2 = s.reg 2#5 := regs.2.2.1
  have a : (cubeStandardEntered base s).reg 10 = s.reg 2#5 + 144#64 := regs.2.2.2.1
  have b : (cubeStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have c : (cubeStandardEntered base s).reg 12 = s.reg 2#5 + 48#64 := regs.2.2.2.2.2.1
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 80#64).toNat = (s.reg 2#5).toNat - 80 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 80 room
  dsimp only [cubeStandardWorking, stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack,
    resultRegion, leftRegion, rightRegion, Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Contains]
  simp only [sp, a, b, c, add, add48, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro p hit; omega
  · intro p hit; omega
  · intro p hit; omega
  · intro p hit; omega

end Crypto.BlsG1Uncompress.RISCV64
