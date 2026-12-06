import Reference.BlsSecretKey

namespace Crypto.BlsSecretKey

open EthLib.Base.ByteOrder (toBE toLE)

theorem reference_vectors :
    reference (toBE 32 0) = none ∧
    reference (toBE 32 1) = some (toLE 32 1) ∧
    reference (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) =
      some (toLE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) ∧
    reference (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) = none ∧
    reference (toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000002) = none ∧
    reference (toBE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = none := by
  decide +kernel

end Crypto.BlsSecretKey
