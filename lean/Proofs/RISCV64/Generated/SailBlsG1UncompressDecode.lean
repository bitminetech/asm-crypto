import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part4
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part5
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part6
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part7
import Proofs.RISCV64.Generated.SailBlsG1UncompressDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1UncompressStarts : List Nat := blsg1uncompressDecodeStarts0 ++ (blsg1uncompressDecodeStarts1 ++ (blsg1uncompressDecodeStarts2 ++ (blsg1uncompressDecodeStarts3 ++ (blsg1uncompressDecodeStarts4 ++ (blsg1uncompressDecodeStarts5 ++ (blsg1uncompressDecodeStarts6 ++ (blsg1uncompressDecodeStarts7 ++ (blsg1uncompressDecodeStarts8))))))))

theorem blsg1uncompressDecodeStartsComplete : some (List.range Crypto.BlsG1Uncompress.riscvInstructions.length) = some checkedBlsG1UncompressStarts := by
  decide +kernel

theorem blsg1uncompressDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1UncompressStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Uncompress.riscvInstructions) s off := by
  simp only [checkedBlsG1UncompressStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blsg1uncompressDecodePart0 s profile off h0
  · exact blsg1uncompressDecodePart1 s profile off h1
  · exact blsg1uncompressDecodePart2 s profile off h2
  · exact blsg1uncompressDecodePart3 s profile off h3
  · exact blsg1uncompressDecodePart4 s profile off h4
  · exact blsg1uncompressDecodePart5 s profile off h5
  · exact blsg1uncompressDecodePart6 s profile off h6
  · exact blsg1uncompressDecodePart7 s profile off h7
  · exact blsg1uncompressDecodePart8 s profile off h8

#print axioms blsg1uncompressDecodeStartsComplete
#print axioms blsg1uncompressDecodeAtStarts

end Crypto.RISCV64.SailPort
