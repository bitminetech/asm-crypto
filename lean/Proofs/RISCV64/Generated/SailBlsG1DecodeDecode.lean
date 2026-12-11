import Proofs.RISCV64.Generated.SailBlsG1DecodeDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1DecodeDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1DecodeDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1DecodeDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1DecodeStarts : List Nat := blsg1decodeDecodeStarts0 ++ (blsg1decodeDecodeStarts1 ++ (blsg1decodeDecodeStarts2 ++ (blsg1decodeDecodeStarts3)))

theorem blsg1decodeDecodeStartsComplete : some (List.range Crypto.BlsG1Decode.Image.riscvInstructions.length) = some checkedBlsG1DecodeStarts := by
  decide +kernel

theorem blsg1decodeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1DecodeStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Decode.Image.riscvInstructions) s off := by
  simp only [checkedBlsG1DecodeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg1decodeDecodePart0 s profile off h0
  · exact blsg1decodeDecodePart1 s profile off h1
  · exact blsg1decodeDecodePart2 s profile off h2
  · exact blsg1decodeDecodePart3 s profile off h3

#print axioms blsg1decodeDecodeStartsComplete
#print axioms blsg1decodeDecodeAtStarts

end Crypto.RISCV64.SailPort
