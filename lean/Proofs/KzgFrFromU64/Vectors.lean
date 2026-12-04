import Reference.KzgFrFromU64

namespace Crypto.Kzg.FrFromU64

open EthLib.Base.ByteOrder (toLE)

/-- Montgomery encodings of zero, one, a mixed register value, and the maximum unsigned input. -/
theorem reference_vectors :
    referenceBytes 0x0#64 = toLE 32 0x0 ∧
    referenceBytes 0x1#64 = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    referenceBytes 0x123456789abcdef#64 = toLE 32 0x4c45588487922e8f4d1ab92da58ae62b57fe826714354f30a399177759e3b4ac ∧
    referenceBytes 0xffffffffffffffff#64 = toLE 32 0x189a63af0611ebb194a9bd4fc722dfc8e703ca6c732f465c98da28c0121c886 := by
  decide +kernel

end Crypto.Kzg.FrFromU64
