import Proofs.RISCV64.Generated.SailBlsG1CompressDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1CompressDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1CompressDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1CompressDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1CompressStarts : List Nat := blsg1compressDecodeStarts0 ++ (blsg1compressDecodeStarts1 ++ (blsg1compressDecodeStarts2 ++ (blsg1compressDecodeStarts3)))

theorem blsg1compressDecodeStartsComplete : some (List.range Crypto.BlsG1Compress.riscvInstructions.length) = some checkedBlsG1CompressStarts := by
  decide +kernel

theorem blsg1compressDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1CompressStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Compress.riscvInstructions) s off := by
  simp only [checkedBlsG1CompressStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg1compressDecodePart0 s profile off h0
  · exact blsg1compressDecodePart1 s profile off h1
  · exact blsg1compressDecodePart2 s profile off h2
  · exact blsg1compressDecodePart3 s profile off h3

#print axioms blsg1compressDecodeStartsComplete
#print axioms blsg1compressDecodeAtStarts

end Crypto.RISCV64.SailPort
