import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part3
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part4
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part5
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part6
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part7
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part8
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part9
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part10
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part11
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part12
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part13
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode.Part14

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FeMulStarts : List Nat := ed25519femulDecodeStarts0 ++ (ed25519femulDecodeStarts1 ++ (ed25519femulDecodeStarts2 ++ (ed25519femulDecodeStarts3 ++ (ed25519femulDecodeStarts4 ++ (ed25519femulDecodeStarts5 ++ (ed25519femulDecodeStarts6 ++ (ed25519femulDecodeStarts7 ++ (ed25519femulDecodeStarts8 ++ (ed25519femulDecodeStarts9 ++ (ed25519femulDecodeStarts10 ++ (ed25519femulDecodeStarts11 ++ (ed25519femulDecodeStarts12 ++ (ed25519femulDecodeStarts13 ++ (ed25519femulDecodeStarts14))))))))))))))

theorem ed25519femulDecodeStartsComplete : some (List.range Crypto.Ed25519.FeMul.RISCV64.instructions.length) = some checkedEd25519FeMulStarts := by
  decide +kernel

theorem ed25519femulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FeMulStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s off := by
  simp only [checkedEd25519FeMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact ed25519femulDecodePart0 s profile off h0
  · exact ed25519femulDecodePart1 s profile off h1
  · exact ed25519femulDecodePart2 s profile off h2
  · exact ed25519femulDecodePart3 s profile off h3
  · exact ed25519femulDecodePart4 s profile off h4
  · exact ed25519femulDecodePart5 s profile off h5
  · exact ed25519femulDecodePart6 s profile off h6
  · exact ed25519femulDecodePart7 s profile off h7
  · exact ed25519femulDecodePart8 s profile off h8
  · exact ed25519femulDecodePart9 s profile off h9
  · exact ed25519femulDecodePart10 s profile off h10
  · exact ed25519femulDecodePart11 s profile off h11
  · exact ed25519femulDecodePart12 s profile off h12
  · exact ed25519femulDecodePart13 s profile off h13
  · exact ed25519femulDecodePart14 s profile off h14

#print axioms ed25519femulDecodeStartsComplete
#print axioms ed25519femulDecodeAtStarts

end Crypto.RISCV64.SailPort
