import Reference.KzgFrFromDigest

namespace Crypto.Kzg.FrFromDigest

open EthLib.Base.ByteOrder (toBE toLE)

/-- Include input digests above the modulus and a digest with all 256 input bits set. -/
theorem reference_vectors :
    referenceBytes (toBE 32 0x0) = toLE 32 0x0 ∧
    referenceBytes (toBE 32 0x1) = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    referenceBytes (toBE 32 0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) = toLE 32 0x4d10b6452685f411e8b04ce20ed289b81a8f2abb06dcb192e1130ea33211e5ad ∧
    referenceBytes (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) = toLE 32 0x0 ∧
    referenceBytes (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000002) = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    referenceBytes (toBE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = toLE 32 0x6311cfd31c3276e99f809cae8f39c19f26a5d9d4878d7020c999e98df3f29c70 := by
  decide +kernel

end Crypto.Kzg.FrFromDigest
