import Proofs.BlsG1Uncompress.RISCVNegStandardReplay
import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)

attribute [local irreducible] negStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem neg_standard_geometry (base : Addr) (s : CPU)
    (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (Region.mk ((negStandardEntered base s).reg 10#5) 48).Valid ∧
    (Region.mk ((negStandardEntered base s).reg 11#5) 48).Valid ∧
    (Region.mk ((negStandardEntered base s).reg 11#5) 48).Disjoint
      (Region.mk ((negStandardEntered base s).reg 10#5) 48) := by
  have regs := neg_standard_entered base s
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  dsimp only [Region.Valid, Region.Disjoint, Region.Contains, Region.base, Region.bytes]
  simp only [regs.2.2.2.1, regs.2.2.2.2.1, add48, add144]
  refine ⟨?_, ?_, ?_⟩ <;> (intros; omega)

theorem neg_standard_alignment (base : Addr) (s : CPU)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    ((negStandardEntered base s).reg 10#5).toNat % 8 = 0 ∧
    ((negStandardEntered base s).reg 11#5).toNat % 8 = 0 := by
  have regs := neg_standard_entered base s
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  simp only [regs.2.2.2.1, regs.2.2.2.2.1, add48, add144]
  omega

end Crypto.BlsG1Uncompress.RISCV64
