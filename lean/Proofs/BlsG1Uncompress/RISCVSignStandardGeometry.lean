import Proofs.BlsG1Uncompress.RISCVSignStandardSetup
import Proofs.BlsG1Uncompress.RISCVSignStandardView
import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpSignBit.RISCV64.StandardCall (inputRegion outputRegion stackRegion)

attribute [local irreducible] signStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

def signStandardWorking (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 400#64, 600⟩

theorem sign_standard_geometry (base : Addr) (s : CPU)
    (room : 400 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 200 ≤ 2^64) :
    (stackRegion (signStandardEntered base s)).Valid ∧
    (inputRegion (signStandardEntered base s)).Valid ∧
    (outputRegion (signStandardEntered base s)).Valid ∧
    (outputRegion (signStandardEntered base s)).Disjoint (inputRegion (signStandardEntered base s)) ∧
    (stackRegion (signStandardEntered base s)).Disjoint (inputRegion (signStandardEntered base s)) ∧
    (stackRegion (signStandardEntered base s)).Disjoint (outputRegion (signStandardEntered base s)) ∧
    (signStandardWorking s).Valid ∧
    (∀ p, (stackRegion (signStandardEntered base s)).Contains p → (signStandardWorking s).Contains p) ∧
    (∀ p, (inputRegion (signStandardEntered base s)).Contains p → (signStandardWorking s).Contains p) ∧
    (∀ p, (outputRegion (signStandardEntered base s)).Contains p → (signStandardWorking s).Contains p) := by
  have regs := sign_standard_entered base s
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add192 : (s.reg 2#5 + 192#64).toNat = (s.reg 2#5).toNat + 192 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have sub : (s.reg 2#5 - 400#64).toNat = (s.reg 2#5).toNat - 400 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 400 room
  dsimp only [stackRegion, inputRegion, outputRegion, signStandardWorking,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Disjoint, Crypto.Baseline.Region.Contains]
  simp only [regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, add48, add192, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)

theorem sign_standard_alignment (base : Addr) (s : CPU)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 200 ≤ 2^64) :
    ((signStandardEntered base s).reg 2#5).toNat % 16 = 0 ∧
    (inputRegion (signStandardEntered base s)).base.toNat % 8 = 0 ∧
    (outputRegion (signStandardEntered base s)).base.toNat % 8 = 0 := by
  have regs := sign_standard_entered base s
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add192 : (s.reg 2#5 + 192#64).toNat = (s.reg 2#5).toNat + 192 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  dsimp only [inputRegion, outputRegion]
  simp only [regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, add48, add192]
  omega

end Crypto.BlsG1Uncompress.RISCV64
