import Proofs.RISCV64.Generated.SailBlsG2CompressDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2CompressDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2CompressDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2CompressDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2CompressStarts : List Nat := blsg2compressDecodeStarts0 ++ (blsg2compressDecodeStarts1 ++ (blsg2compressDecodeStarts2 ++ (blsg2compressDecodeStarts3)))

theorem blsg2compressDecodeStartsComplete : some (List.range Crypto.BlsG2Compress.riscvInstructions.length) = some checkedBlsG2CompressStarts := by
  decide +kernel

theorem blsg2compressDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2CompressStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Compress.riscvInstructions) s off := by
  simp only [checkedBlsG2CompressStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg2compressDecodePart0 s profile off h0
  · exact blsg2compressDecodePart1 s profile off h1
  · exact blsg2compressDecodePart2 s profile off h2
  · exact blsg2compressDecodePart3 s profile off h3

#print axioms blsg2compressDecodeStartsComplete
#print axioms blsg2compressDecodeAtStarts

end Crypto.RISCV64.SailPort
