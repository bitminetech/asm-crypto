import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part10
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part11
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part12
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part13
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part14
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part15
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part16
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part17
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part18
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part19
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part20
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part21
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part22
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part23
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part24
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part25
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part26
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part27
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part28
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part29
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part30
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part31
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part32
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part33
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part34
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part35
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part36
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part37
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part38
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part39
import Proofs.RISCV64.Generated.SailBlsFpMulDecode.Part40

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpMulStarts : List Nat := blsfpmulDecodeStarts0 ++ (blsfpmulDecodeStarts1 ++ (blsfpmulDecodeStarts2 ++ (blsfpmulDecodeStarts3 ++ (blsfpmulDecodeStarts4 ++ (blsfpmulDecodeStarts5 ++ (blsfpmulDecodeStarts6 ++ (blsfpmulDecodeStarts7 ++ (blsfpmulDecodeStarts8 ++ (blsfpmulDecodeStarts9 ++ (blsfpmulDecodeStarts10 ++ (blsfpmulDecodeStarts11 ++ (blsfpmulDecodeStarts12 ++ (blsfpmulDecodeStarts13 ++ (blsfpmulDecodeStarts14 ++ (blsfpmulDecodeStarts15 ++ (blsfpmulDecodeStarts16 ++ (blsfpmulDecodeStarts17 ++ (blsfpmulDecodeStarts18 ++ (blsfpmulDecodeStarts19 ++ (blsfpmulDecodeStarts20 ++ (blsfpmulDecodeStarts21 ++ (blsfpmulDecodeStarts22 ++ (blsfpmulDecodeStarts23 ++ (blsfpmulDecodeStarts24 ++ (blsfpmulDecodeStarts25 ++ (blsfpmulDecodeStarts26 ++ (blsfpmulDecodeStarts27 ++ (blsfpmulDecodeStarts28 ++ (blsfpmulDecodeStarts29 ++ (blsfpmulDecodeStarts30 ++ (blsfpmulDecodeStarts31 ++ (blsfpmulDecodeStarts32 ++ (blsfpmulDecodeStarts33 ++ (blsfpmulDecodeStarts34 ++ (blsfpmulDecodeStarts35 ++ (blsfpmulDecodeStarts36 ++ (blsfpmulDecodeStarts37 ++ (blsfpmulDecodeStarts38 ++ (blsfpmulDecodeStarts39 ++ (blsfpmulDecodeStarts40))))))))))))))))))))))))))))))))))))))))

theorem blsfpmulDecodeStartsComplete : some (List.range Crypto.BlsFpMul.riscvInstructions.length) = some checkedBlsFpMulStarts := by
  decide +kernel

theorem blsfpmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpMulStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.riscvInstructions) s off := by
  simp only [checkedBlsFpMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40
  · exact blsfpmulDecodePart0 s profile off h0
  · exact blsfpmulDecodePart1 s profile off h1
  · exact blsfpmulDecodePart2 s profile off h2
  · exact blsfpmulDecodePart3 s profile off h3
  · exact blsfpmulDecodePart4 s profile off h4
  · exact blsfpmulDecodePart5 s profile off h5
  · exact blsfpmulDecodePart6 s profile off h6
  · exact blsfpmulDecodePart7 s profile off h7
  · exact blsfpmulDecodePart8 s profile off h8
  · exact blsfpmulDecodePart9 s profile off h9
  · exact blsfpmulDecodePart10 s profile off h10
  · exact blsfpmulDecodePart11 s profile off h11
  · exact blsfpmulDecodePart12 s profile off h12
  · exact blsfpmulDecodePart13 s profile off h13
  · exact blsfpmulDecodePart14 s profile off h14
  · exact blsfpmulDecodePart15 s profile off h15
  · exact blsfpmulDecodePart16 s profile off h16
  · exact blsfpmulDecodePart17 s profile off h17
  · exact blsfpmulDecodePart18 s profile off h18
  · exact blsfpmulDecodePart19 s profile off h19
  · exact blsfpmulDecodePart20 s profile off h20
  · exact blsfpmulDecodePart21 s profile off h21
  · exact blsfpmulDecodePart22 s profile off h22
  · exact blsfpmulDecodePart23 s profile off h23
  · exact blsfpmulDecodePart24 s profile off h24
  · exact blsfpmulDecodePart25 s profile off h25
  · exact blsfpmulDecodePart26 s profile off h26
  · exact blsfpmulDecodePart27 s profile off h27
  · exact blsfpmulDecodePart28 s profile off h28
  · exact blsfpmulDecodePart29 s profile off h29
  · exact blsfpmulDecodePart30 s profile off h30
  · exact blsfpmulDecodePart31 s profile off h31
  · exact blsfpmulDecodePart32 s profile off h32
  · exact blsfpmulDecodePart33 s profile off h33
  · exact blsfpmulDecodePart34 s profile off h34
  · exact blsfpmulDecodePart35 s profile off h35
  · exact blsfpmulDecodePart36 s profile off h36
  · exact blsfpmulDecodePart37 s profile off h37
  · exact blsfpmulDecodePart38 s profile off h38
  · exact blsfpmulDecodePart39 s profile off h39
  · exact blsfpmulDecodePart40 s profile off h40

#print axioms blsfpmulDecodeStartsComplete
#print axioms blsfpmulDecodeAtStarts

end Crypto.RISCV64.SailPort
