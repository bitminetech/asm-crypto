import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part0
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part1
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part2
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part3
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part4
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part5
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part6
import Proofs.RISCV64.Generated.SailBlsMillerDoubleDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsMillerDoubleStarts : List Nat := blsmillerdoubleDecodeStarts0 ++ (blsmillerdoubleDecodeStarts1 ++ (blsmillerdoubleDecodeStarts2 ++ (blsmillerdoubleDecodeStarts3 ++ (blsmillerdoubleDecodeStarts4 ++ (blsmillerdoubleDecodeStarts5 ++ (blsmillerdoubleDecodeStarts6 ++ (blsmillerdoubleDecodeStarts7)))))))

theorem blsmillerdoubleDecodeStartsComplete : some (List.range Crypto.BlsMillerDouble.Image.riscvInstructions.length) = some checkedBlsMillerDoubleStarts := by
  decide +kernel

theorem blsmillerdoubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsMillerDoubleStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s off := by
  simp only [checkedBlsMillerDoubleStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact blsmillerdoubleDecodePart0 s profile off h0
  · exact blsmillerdoubleDecodePart1 s profile off h1
  · exact blsmillerdoubleDecodePart2 s profile off h2
  · exact blsmillerdoubleDecodePart3 s profile off h3
  · exact blsmillerdoubleDecodePart4 s profile off h4
  · exact blsmillerdoubleDecodePart5 s profile off h5
  · exact blsmillerdoubleDecodePart6 s profile off h6
  · exact blsmillerdoubleDecodePart7 s profile off h7

#print axioms blsmillerdoubleDecodeStartsComplete
#print axioms blsmillerdoubleDecodeAtStarts

end Crypto.RISCV64.SailPort
