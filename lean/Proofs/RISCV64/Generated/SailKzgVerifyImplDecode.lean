import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part0
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part1
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part2
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part3
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part4
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part5
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part6
import Proofs.RISCV64.Generated.SailKzgVerifyImplDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgVerifyImplStarts : List Nat := kzgverifyimplDecodeStarts0 ++ (kzgverifyimplDecodeStarts1 ++ (kzgverifyimplDecodeStarts2 ++ (kzgverifyimplDecodeStarts3 ++ (kzgverifyimplDecodeStarts4 ++ (kzgverifyimplDecodeStarts5 ++ (kzgverifyimplDecodeStarts6 ++ (kzgverifyimplDecodeStarts7)))))))

theorem kzgverifyimplDecodeStartsComplete : some (List.range Crypto.KzgVerifyImpl.Image.riscvInstructions.length) = some checkedKzgVerifyImplStarts := by
  decide +kernel

theorem kzgverifyimplDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgVerifyImplStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyImpl.Image.riscvInstructions) s off := by
  simp only [checkedKzgVerifyImplStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact kzgverifyimplDecodePart0 s profile off h0
  · exact kzgverifyimplDecodePart1 s profile off h1
  · exact kzgverifyimplDecodePart2 s profile off h2
  · exact kzgverifyimplDecodePart3 s profile off h3
  · exact kzgverifyimplDecodePart4 s profile off h4
  · exact kzgverifyimplDecodePart5 s profile off h5
  · exact kzgverifyimplDecodePart6 s profile off h6
  · exact kzgverifyimplDecodePart7 s profile off h7

#print axioms kzgverifyimplDecodeStartsComplete
#print axioms kzgverifyimplDecodeAtStarts

end Crypto.RISCV64.SailPort
