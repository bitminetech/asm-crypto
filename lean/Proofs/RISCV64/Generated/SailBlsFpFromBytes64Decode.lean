import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part0
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part1
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part2
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part3
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part4
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part5
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part6
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part7
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part8
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part9
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part10
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode.Part11

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpFromBytes64Starts : List Nat := blsfpfrombytes64DecodeStarts0 ++ (blsfpfrombytes64DecodeStarts1 ++ (blsfpfrombytes64DecodeStarts2 ++ (blsfpfrombytes64DecodeStarts3 ++ (blsfpfrombytes64DecodeStarts4 ++ (blsfpfrombytes64DecodeStarts5 ++ (blsfpfrombytes64DecodeStarts6 ++ (blsfpfrombytes64DecodeStarts7 ++ (blsfpfrombytes64DecodeStarts8 ++ (blsfpfrombytes64DecodeStarts9 ++ (blsfpfrombytes64DecodeStarts10 ++ (blsfpfrombytes64DecodeStarts11)))))))))))

theorem blsfpfrombytes64DecodeStartsComplete : some (List.range Crypto.BlsFpFromBytes64.riscvInstructions.length) = some checkedBlsFpFromBytes64Starts := by
  decide +kernel

theorem blsfpfrombytes64DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpFromBytes64Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s off := by
  simp only [checkedBlsFpFromBytes64Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact blsfpfrombytes64DecodePart0 s profile off h0
  · exact blsfpfrombytes64DecodePart1 s profile off h1
  · exact blsfpfrombytes64DecodePart2 s profile off h2
  · exact blsfpfrombytes64DecodePart3 s profile off h3
  · exact blsfpfrombytes64DecodePart4 s profile off h4
  · exact blsfpfrombytes64DecodePart5 s profile off h5
  · exact blsfpfrombytes64DecodePart6 s profile off h6
  · exact blsfpfrombytes64DecodePart7 s profile off h7
  · exact blsfpfrombytes64DecodePart8 s profile off h8
  · exact blsfpfrombytes64DecodePart9 s profile off h9
  · exact blsfpfrombytes64DecodePart10 s profile off h10
  · exact blsfpfrombytes64DecodePart11 s profile off h11

#print axioms blsfpfrombytes64DecodeStartsComplete
#print axioms blsfpfrombytes64DecodeAtStarts

end Crypto.RISCV64.SailPort
