import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part4
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part5
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part6
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part7
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part8
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part9
import Proofs.RISCV64.Generated.SailBlsG2UncompressDecode.Part10

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2UncompressStarts : List Nat := blsg2uncompressDecodeStarts0 ++ (blsg2uncompressDecodeStarts1 ++ (blsg2uncompressDecodeStarts2 ++ (blsg2uncompressDecodeStarts3 ++ (blsg2uncompressDecodeStarts4 ++ (blsg2uncompressDecodeStarts5 ++ (blsg2uncompressDecodeStarts6 ++ (blsg2uncompressDecodeStarts7 ++ (blsg2uncompressDecodeStarts8 ++ (blsg2uncompressDecodeStarts9 ++ (blsg2uncompressDecodeStarts10))))))))))

theorem blsg2uncompressDecodeStartsComplete : some (List.range Crypto.BlsG2Uncompress.riscvInstructions.length) = some checkedBlsG2UncompressStarts := by
  decide +kernel

theorem blsg2uncompressDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2UncompressStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Uncompress.riscvInstructions) s off := by
  simp only [checkedBlsG2UncompressStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact blsg2uncompressDecodePart0 s profile off h0
  · exact blsg2uncompressDecodePart1 s profile off h1
  · exact blsg2uncompressDecodePart2 s profile off h2
  · exact blsg2uncompressDecodePart3 s profile off h3
  · exact blsg2uncompressDecodePart4 s profile off h4
  · exact blsg2uncompressDecodePart5 s profile off h5
  · exact blsg2uncompressDecodePart6 s profile off h6
  · exact blsg2uncompressDecodePart7 s profile off h7
  · exact blsg2uncompressDecodePart8 s profile off h8
  · exact blsg2uncompressDecodePart9 s profile off h9
  · exact blsg2uncompressDecodePart10 s profile off h10

#print axioms blsg2uncompressDecodeStartsComplete
#print axioms blsg2uncompressDecodeAtStarts

end Crypto.RISCV64.SailPort
