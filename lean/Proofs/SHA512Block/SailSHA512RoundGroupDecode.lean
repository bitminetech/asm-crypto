import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part0
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part1
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part2
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part3
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part4
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part5
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part6
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part7
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part8
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part9
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part10
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part11
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part12
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part13
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part14
import Proofs.SHA512Block.SailSHA512RoundGroupDecode.Part15

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512RoundGroupStarts : List Nat := sha512roundgroupDecodeStarts0 ++ (sha512roundgroupDecodeStarts1 ++ (sha512roundgroupDecodeStarts2 ++ (sha512roundgroupDecodeStarts3 ++ (sha512roundgroupDecodeStarts4 ++ (sha512roundgroupDecodeStarts5 ++ (sha512roundgroupDecodeStarts6 ++ (sha512roundgroupDecodeStarts7 ++ (sha512roundgroupDecodeStarts8 ++ (sha512roundgroupDecodeStarts9 ++ (sha512roundgroupDecodeStarts10 ++ (sha512roundgroupDecodeStarts11 ++ (sha512roundgroupDecodeStarts12 ++ (sha512roundgroupDecodeStarts13 ++ (sha512roundgroupDecodeStarts14 ++ (sha512roundgroupDecodeStarts15)))))))))))))))

theorem sha512roundgroupDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.roundGroupImage.length) = some checkedSHA512RoundGroupStarts := by
  decide +kernel

theorem sha512roundgroupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512RoundGroupStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.roundGroupImage) s off := by
  simp only [checkedSHA512RoundGroupStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · exact sha512roundgroupDecodePart0 s profile off h0
  · exact sha512roundgroupDecodePart1 s profile off h1
  · exact sha512roundgroupDecodePart2 s profile off h2
  · exact sha512roundgroupDecodePart3 s profile off h3
  · exact sha512roundgroupDecodePart4 s profile off h4
  · exact sha512roundgroupDecodePart5 s profile off h5
  · exact sha512roundgroupDecodePart6 s profile off h6
  · exact sha512roundgroupDecodePart7 s profile off h7
  · exact sha512roundgroupDecodePart8 s profile off h8
  · exact sha512roundgroupDecodePart9 s profile off h9
  · exact sha512roundgroupDecodePart10 s profile off h10
  · exact sha512roundgroupDecodePart11 s profile off h11
  · exact sha512roundgroupDecodePart12 s profile off h12
  · exact sha512roundgroupDecodePart13 s profile off h13
  · exact sha512roundgroupDecodePart14 s profile off h14
  · exact sha512roundgroupDecodePart15 s profile off h15

#print axioms sha512roundgroupDecodeStartsComplete
#print axioms sha512roundgroupDecodeAtStarts

end Crypto.RISCV64.SailPort
