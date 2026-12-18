import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part1
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part2
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part3
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part4
import Proofs.RISCV64.Generated.SailBlsMillerAddDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsMillerAddStarts : List Nat := blsmilleraddDecodeStarts0 ++ (blsmilleraddDecodeStarts1 ++ (blsmilleraddDecodeStarts2 ++ (blsmilleraddDecodeStarts3 ++ (blsmilleraddDecodeStarts4 ++ (blsmilleraddDecodeStarts5)))))

theorem blsmilleraddDecodeStartsComplete : some (List.range Crypto.BlsMillerAdd.Image.riscvInstructions.length) = some checkedBlsMillerAddStarts := by
  decide +kernel

theorem blsmilleraddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsMillerAddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerAdd.Image.riscvInstructions) s off := by
  simp only [checkedBlsMillerAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsmilleraddDecodePart0 s profile off h0
  · exact blsmilleraddDecodePart1 s profile off h1
  · exact blsmilleraddDecodePart2 s profile off h2
  · exact blsmilleraddDecodePart3 s profile off h3
  · exact blsmilleraddDecodePart4 s profile off h4
  · exact blsmilleraddDecodePart5 s profile off h5

#print axioms blsmilleraddDecodeStartsComplete
#print axioms blsmilleraddDecodeAtStarts

end Crypto.RISCV64.SailPort
