import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part0
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part1
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part2
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part3
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part4
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgTrustedSetupOfBytesStarts : List Nat := kzgtrustedsetupofbytesDecodeStarts0 ++ (kzgtrustedsetupofbytesDecodeStarts1 ++ (kzgtrustedsetupofbytesDecodeStarts2 ++ (kzgtrustedsetupofbytesDecodeStarts3 ++ (kzgtrustedsetupofbytesDecodeStarts4 ++ (kzgtrustedsetupofbytesDecodeStarts5)))))

theorem kzgtrustedsetupofbytesDecodeStartsComplete : some (List.range Crypto.KzgTrustedSetupOfBytes.Image.riscvInstructions.length) = some checkedKzgTrustedSetupOfBytesStarts := by
  decide +kernel

theorem kzgtrustedsetupofbytesDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgTrustedSetupOfBytesStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgTrustedSetupOfBytes.Image.riscvInstructions) s off := by
  simp only [checkedKzgTrustedSetupOfBytesStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgtrustedsetupofbytesDecodePart0 s profile off h0
  · exact kzgtrustedsetupofbytesDecodePart1 s profile off h1
  · exact kzgtrustedsetupofbytesDecodePart2 s profile off h2
  · exact kzgtrustedsetupofbytesDecodePart3 s profile off h3
  · exact kzgtrustedsetupofbytesDecodePart4 s profile off h4
  · exact kzgtrustedsetupofbytesDecodePart5 s profile off h5

#print axioms kzgtrustedsetupofbytesDecodeStartsComplete
#print axioms kzgtrustedsetupofbytesDecodeAtStarts

end Crypto.RISCV64.SailPort
