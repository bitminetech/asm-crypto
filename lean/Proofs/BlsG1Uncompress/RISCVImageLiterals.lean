import Proofs.BlsG1Uncompress.RISCVParserSignReturn
import Proofs.BlsG1Uncompress.ARMImageLiterals

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (Addr Memory)
open Crypto.BlsFpNeg.ARM64 (readWords)

/-- The exact six little-endian words checked by the linked-image binder encode
    the Montgomery representation of one used in a finite projective point. -/
theorem one_value_of_image_words (m : Memory) (p : Addr)
    (words : readWords m p = Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .one) :
    (readWords m p).bytes = EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) := by
  rw [words]
  decide +kernel

end Crypto.BlsG1Uncompress.RISCV64
