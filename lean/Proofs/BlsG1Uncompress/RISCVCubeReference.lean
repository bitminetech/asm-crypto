import Proofs.BlsG1Uncompress.RISCVCubeStandardCall
import Proofs.BlsG1Uncompress.RISCVSquareReference

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (encoded expected resultRegion leftRegion rightRegion)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem cube_standard_reference (base : Addr) (s out : CPU)
    (value : encoded (readLimbs out.mem (resultRegion (cubeStandardEntered base s)).base) =
      expected (cubeStandardEntered base s)) :
    (readLimbs out.mem (s.reg 2#5 + 48#64)).bytes =
      Crypto.BlsFpMul.referenceBytes (readLimbs s.mem (s.reg 2#5 + 144#64)).bytes (readLimbs s.mem (s.reg 2#5)).bytes := by
  have regs := cube_standard_entered base s
  have left : (cubeStandardEntered base s).reg 10 = s.reg 2#5 + 144#64 := regs.2.2.2.1
  have right : (cubeStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have dst : (cubeStandardEntered base s).reg 12 = s.reg 2#5 + 48#64 := regs.2.2.2.2.2.1
  simpa only [resultRegion, leftRegion, rightRegion, expected, left, right, dst, regs.2.2.2.2.2.2,
    standard_encoded_words, Crypto.BlsFpMul.ethlib_agreement] using value


theorem cube_standard_bound (base : Addr) (s out : CPU)
    (value : encoded (readLimbs out.mem (resultRegion (cubeStandardEntered base s)).base) =
      expected (cubeStandardEntered base s)) :
    (readLimbs out.mem (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
  have result := cube_standard_reference base s out value
  have equality := congrArg ofLE result
  rw [Crypto.BlsFpNeg.ofLE_words] at equality
  unfold Crypto.BlsFpMul.referenceBytes at equality
  rw [EthLib.Base.ByteOrder.ofLE_toLE] at equality
  have bounded : Crypto.BlsFpMul.referenceValue (ofLE (readLimbs s.mem (s.reg 2#5 + 144#64)).bytes)
      (ofLE (readLimbs s.mem (s.reg 2#5)).bytes) < Crypto.BlsFpNeg.modulus :=
    Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  exact equality ▸ lt_of_le_of_lt (Nat.mod_le _ _) bounded

end Crypto.BlsG1Uncompress.RISCV64
