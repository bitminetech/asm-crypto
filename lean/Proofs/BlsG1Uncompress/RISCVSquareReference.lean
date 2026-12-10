import Proofs.BlsG1Uncompress.RISCVSquareStandardCall

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (encoded expected resultRegion leftRegion rightRegion)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem standard_encoded_words (w : Crypto.BlsFpNeg.Words) : encoded w = w.bytes := by
  unfold encoded
  rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE]

theorem square_standard_reference (base : Addr) (s out : CPU)
    (value : encoded (readLimbs out.mem (resultRegion (squareStandardEntered base s)).base) =
      expected (squareStandardEntered base s)) :
    (readLimbs out.mem (s.reg 2#5 + 144#64)).bytes =
      Crypto.BlsFpMul.referenceBytes (readLimbs s.mem (s.reg 2#5)).bytes (readLimbs s.mem (s.reg 2#5)).bytes := by
  have regs := square_standard_entered base s
  have left : (squareStandardEntered base s).reg 10 = s.reg 2#5 := regs.2.2.2.1
  have right : (squareStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have dst : (squareStandardEntered base s).reg 12 = s.reg 2#5 + 144#64 := regs.2.2.2.2.2.1
  simpa only [resultRegion, leftRegion, rightRegion, expected, left, right, dst, regs.2.2.2.2.2.2,
    standard_encoded_words, Crypto.BlsFpMul.ethlib_agreement] using value

end Crypto.BlsG1Uncompress.RISCV64
