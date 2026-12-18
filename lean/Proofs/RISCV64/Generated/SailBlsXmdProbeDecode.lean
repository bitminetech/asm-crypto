import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part0
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part1
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part2
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part3
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part4
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part5
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part6
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part7
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part8
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode.Part9

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsXmdProbeStarts : List Nat := blsxmdprobeDecodeStarts0 ++ (blsxmdprobeDecodeStarts1 ++ (blsxmdprobeDecodeStarts2 ++ (blsxmdprobeDecodeStarts3 ++ (blsxmdprobeDecodeStarts4 ++ (blsxmdprobeDecodeStarts5 ++ (blsxmdprobeDecodeStarts6 ++ (blsxmdprobeDecodeStarts7 ++ (blsxmdprobeDecodeStarts8 ++ (blsxmdprobeDecodeStarts9)))))))))

theorem blsxmdprobeDecodeStartsComplete : some (List.range Crypto.BlsXmd.RISCV64.probeInstructions.length) = some checkedBlsXmdProbeStarts := by
  decide +kernel

theorem blsxmdprobeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsXmdProbeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.probeInstructions) s off := by
  simp only [checkedBlsXmdProbeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact blsxmdprobeDecodePart0 s profile off h0
  · exact blsxmdprobeDecodePart1 s profile off h1
  · exact blsxmdprobeDecodePart2 s profile off h2
  · exact blsxmdprobeDecodePart3 s profile off h3
  · exact blsxmdprobeDecodePart4 s profile off h4
  · exact blsxmdprobeDecodePart5 s profile off h5
  · exact blsxmdprobeDecodePart6 s profile off h6
  · exact blsxmdprobeDecodePart7 s profile off h7
  · exact blsxmdprobeDecodePart8 s profile off h8
  · exact blsxmdprobeDecodePart9 s profile off h9

#print axioms blsxmdprobeDecodeStartsComplete
#print axioms blsxmdprobeDecodeAtStarts

end Crypto.RISCV64.SailPort
