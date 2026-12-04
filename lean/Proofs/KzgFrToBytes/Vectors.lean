import Reference.KzgFrToBytes

namespace Crypto.Kzg.FrToBytes

open EthLib.Base.ByteOrder (toBE toLE)

/-- Check reduced and unreduced inputs, including the Montgomery encodings of one and two. -/
theorem reference_vectors :
    referenceBytes (toLE 32 0x0) = toBE 32 0x0 ∧
    referenceBytes (toLE 32 0x1) = toBE 32 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040 ∧
    referenceBytes (toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe) = toBE 32 0x1 ∧
    referenceBytes (toLE 32 0x304962b3598a0adf33189fdfd9789feab1096ff40006900400000003fffffffc) = toBE 32 0x2 ∧
    referenceBytes (toLE 32 0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) = toBE 32 0x56af5ffc50887798ad95d61a26fcbbc666e312a0373670243084d18a2b3dd41 ∧
    referenceBytes (toLE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) = toBE 32 0x0 ∧
    referenceBytes (toLE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000002) = toBE 32 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040 ∧
    referenceBytes (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = toBE 32 0x582f20bff99cdff0c135d07dba2ab19aa84dd973f621eb9fec08a495018a3fc2 := by
  decide +kernel

end Crypto.Kzg.FrToBytes
