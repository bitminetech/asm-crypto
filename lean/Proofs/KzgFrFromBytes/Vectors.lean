import Reference.KzgFrFromBytes

namespace Crypto.Kzg.FrFromBytes

open EthLib.Base.ByteOrder (toBE toLE)

/-- Exercise accepted and rejected encodings at the canonicality boundary. -/
theorem reference_vectors :
    parse (toBE 32 0) = some (toLE 32 0) ∧
    parse (toBE 32 1) = some (toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe) ∧
    parse (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) =
      some (toLE 32 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003) ∧
    parse (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) = none ∧
    parse (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000002) = none ∧
    parse (toBE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = none := by
  decide +kernel

end Crypto.Kzg.FrFromBytes
