import Proofs.BlsG1Uncompress.ReferenceAgreement

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (toLE ofLE)

/-- The finite wrapper schedule is the pinned EthLib G1 uncompression result. -/
theorem finite_input_reference (input : FieldElement)
    (compressed : input[0] &&& 0x80 ≠ 0) (finite : input[0] &&& 0x40 = 0) :
    reference input = (Crypto.BlsFpFromBytes.reference (input.set 0 (input[0] &&& 0x1f))).bind
      (fun x => (Crypto.BlsFpSqrt.reference (ofLE (rhs x))).map (fun root =>
        let y := toLE 48 root
        ⟨x, if Crypto.BlsFpSignBit.reference y = BitVec.ofNat 64 (decide (input[0] &&& 0x20 ≠ 0)).toNat
          then y else toLE 48 (Crypto.BlsFpNeg.reference y), toLE 48 (2 ^ 384 % modulus)⟩)) :=
  (schedule_eq_reference input).symm.trans (schedule_finite input compressed finite)

end Crypto.BlsG1Uncompress.RISCV64
