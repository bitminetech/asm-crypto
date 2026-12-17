import Proofs.RISCV64.Generated.SailBlsG2DecodeDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2DecodeDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2DecodeDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2DecodeDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2DecodeStarts : List Nat := blsg2decodeDecodeStarts0 ++ (blsg2decodeDecodeStarts1 ++ (blsg2decodeDecodeStarts2 ++ (blsg2decodeDecodeStarts3)))

theorem blsg2decodeDecodeStartsComplete : some (List.range Crypto.BlsG2Decode.Image.riscvInstructions.length) = some checkedBlsG2DecodeStarts := by
  decide +kernel

theorem blsg2decodeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2DecodeStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Decode.Image.riscvInstructions) s off := by
  simp only [checkedBlsG2DecodeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg2decodeDecodePart0 s profile off h0
  · exact blsg2decodeDecodePart1 s profile off h1
  · exact blsg2decodeDecodePart2 s profile off h2
  · exact blsg2decodeDecodePart3 s profile off h3

#print axioms blsg2decodeDecodeStartsComplete
#print axioms blsg2decodeDecodeAtStarts

end Crypto.RISCV64.SailPort
