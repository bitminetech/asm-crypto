import Reference.KzgShiftVals

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.ShiftVals

private def sevenMontgomery : Nat := 0x351332208fc5a8c4ff9c57876f8457b017e363d300189c0f0000000efffffff1
private def negativeOneMontgomery : Nat := 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003
private def maxResidue : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000

theorem vectors :
    referenceResidues #[] sevenMontgomery = #[] ∧
    referenceResidues #[42] 0 = #[42] ∧
    referenceResidues #[5, 1234, maxResidue, 0, 9] sevenMontgomery =
      #[5, 0x21be, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffd0, 0, 0x5469] ∧
    referenceResidues #[maxResidue, 1, 3, 8] negativeOneMontgomery =
      #[maxResidue, maxResidue, 3, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffffff9] ∧
    referenceResidues #[1, 2, 3, 4] 0 = #[1, 0, 0, 0] := by
  decide +kernel

end Crypto.Kzg.ShiftVals
