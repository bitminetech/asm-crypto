import Proofs.BlsG1Uncompress.RISCVSqrtStandardSetup
import Proofs.BlsG1Uncompress.RISCVSqrtStandardView
import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpSqrt.RISCV64.Standard (inputArea outputArea frame)

attribute [local irreducible] sqrtStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

def sqrtStandardWorking (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 1216#64, 1408⟩

theorem sqrt_standard_geometry (base : Addr) (s : CPU)
    (room : 1216 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (frame (sqrtStandardEntered base s)).Valid ∧
    (inputArea (sqrtStandardEntered base s)).Valid ∧
    (outputArea (sqrtStandardEntered base s)).Valid ∧
    (outputArea (sqrtStandardEntered base s)).Disjoint (inputArea (sqrtStandardEntered base s)) ∧
    (frame (sqrtStandardEntered base s)).Disjoint (inputArea (sqrtStandardEntered base s)) ∧
    (frame (sqrtStandardEntered base s)).Disjoint (outputArea (sqrtStandardEntered base s)) ∧
    (sqrtStandardWorking s).Valid ∧
    (∀ p, (frame (sqrtStandardEntered base s)).Contains p → (sqrtStandardWorking s).Contains p) ∧
    (∀ p, (inputArea (sqrtStandardEntered base s)).Contains p → (sqrtStandardWorking s).Contains p) ∧
    (∀ p, (outputArea (sqrtStandardEntered base s)).Contains p → (sqrtStandardWorking s).Contains p) := by
  have regs := sqrt_standard_entered base s
  have sp : (sqrtStandardEntered base s).reg 2#5 = s.reg 2#5 := regs.2.2.1
  have a : (sqrtStandardEntered base s).reg 10#5 = s.reg 2#5 + 144#64 := regs.2.2.2.1
  have b : (sqrtStandardEntered base s).reg 11#5 = s.reg 2#5 + 48#64 := regs.2.2.2.2.1
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have sub : (s.reg 2#5 - 1216#64).toNat = (s.reg 2#5).toNat - 1216 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 1216 room
  dsimp only [frame, Crypto.HMACSHA256.stackRegion, inputArea, outputArea, sqrtStandardWorking,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Disjoint, Crypto.Baseline.Region.Contains]
  simp only [sp, a, b, add144, add48, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)

theorem sqrt_standard_alignment (base : Addr) (s : CPU)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    ((sqrtStandardEntered base s).reg 2#5).toNat % 16 = 0 ∧
    (inputArea (sqrtStandardEntered base s)).base.toNat % 8 = 0 ∧
    (outputArea (sqrtStandardEntered base s)).base.toNat % 8 = 0 := by
  have regs := sqrt_standard_entered base s
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  dsimp only [inputArea, outputArea]
  simp only [regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, add144, add48]
  omega

end Crypto.BlsG1Uncompress.RISCV64
