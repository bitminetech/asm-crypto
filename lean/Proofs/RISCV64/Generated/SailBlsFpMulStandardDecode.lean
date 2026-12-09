import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part10
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part11
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part12
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part13
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part14
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part15
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part16
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part17
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part18
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part19
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part20
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part21
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part22
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part23
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part24
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part25
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part26
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part27
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part28
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part29
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part30
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part31
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part32
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part33
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part34
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part35
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part36
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part37
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part38
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part39
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode.Part40

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpMulStandardStarts : List Nat := blsfpmulstandardDecodeStarts0 ++ (blsfpmulstandardDecodeStarts1 ++ (blsfpmulstandardDecodeStarts2 ++ (blsfpmulstandardDecodeStarts3 ++ (blsfpmulstandardDecodeStarts4 ++ (blsfpmulstandardDecodeStarts5 ++ (blsfpmulstandardDecodeStarts6 ++ (blsfpmulstandardDecodeStarts7 ++ (blsfpmulstandardDecodeStarts8 ++ (blsfpmulstandardDecodeStarts9 ++ (blsfpmulstandardDecodeStarts10 ++ (blsfpmulstandardDecodeStarts11 ++ (blsfpmulstandardDecodeStarts12 ++ (blsfpmulstandardDecodeStarts13 ++ (blsfpmulstandardDecodeStarts14 ++ (blsfpmulstandardDecodeStarts15 ++ (blsfpmulstandardDecodeStarts16 ++ (blsfpmulstandardDecodeStarts17 ++ (blsfpmulstandardDecodeStarts18 ++ (blsfpmulstandardDecodeStarts19 ++ (blsfpmulstandardDecodeStarts20 ++ (blsfpmulstandardDecodeStarts21 ++ (blsfpmulstandardDecodeStarts22 ++ (blsfpmulstandardDecodeStarts23 ++ (blsfpmulstandardDecodeStarts24 ++ (blsfpmulstandardDecodeStarts25 ++ (blsfpmulstandardDecodeStarts26 ++ (blsfpmulstandardDecodeStarts27 ++ (blsfpmulstandardDecodeStarts28 ++ (blsfpmulstandardDecodeStarts29 ++ (blsfpmulstandardDecodeStarts30 ++ (blsfpmulstandardDecodeStarts31 ++ (blsfpmulstandardDecodeStarts32 ++ (blsfpmulstandardDecodeStarts33 ++ (blsfpmulstandardDecodeStarts34 ++ (blsfpmulstandardDecodeStarts35 ++ (blsfpmulstandardDecodeStarts36 ++ (blsfpmulstandardDecodeStarts37 ++ (blsfpmulstandardDecodeStarts38 ++ (blsfpmulstandardDecodeStarts39 ++ (blsfpmulstandardDecodeStarts40))))))))))))))))))))))))))))))))))))))))

theorem blsfpmulstandardDecodeStartsComplete : some (List.range Crypto.BlsFpMul.Standard.riscvInstructions.length) = some checkedBlsFpMulStandardStarts := by
  decide +kernel

theorem blsfpmulstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpMulStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpMulStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40
  · exact blsfpmulstandardDecodePart0 s profile off h0
  · exact blsfpmulstandardDecodePart1 s profile off h1
  · exact blsfpmulstandardDecodePart2 s profile off h2
  · exact blsfpmulstandardDecodePart3 s profile off h3
  · exact blsfpmulstandardDecodePart4 s profile off h4
  · exact blsfpmulstandardDecodePart5 s profile off h5
  · exact blsfpmulstandardDecodePart6 s profile off h6
  · exact blsfpmulstandardDecodePart7 s profile off h7
  · exact blsfpmulstandardDecodePart8 s profile off h8
  · exact blsfpmulstandardDecodePart9 s profile off h9
  · exact blsfpmulstandardDecodePart10 s profile off h10
  · exact blsfpmulstandardDecodePart11 s profile off h11
  · exact blsfpmulstandardDecodePart12 s profile off h12
  · exact blsfpmulstandardDecodePart13 s profile off h13
  · exact blsfpmulstandardDecodePart14 s profile off h14
  · exact blsfpmulstandardDecodePart15 s profile off h15
  · exact blsfpmulstandardDecodePart16 s profile off h16
  · exact blsfpmulstandardDecodePart17 s profile off h17
  · exact blsfpmulstandardDecodePart18 s profile off h18
  · exact blsfpmulstandardDecodePart19 s profile off h19
  · exact blsfpmulstandardDecodePart20 s profile off h20
  · exact blsfpmulstandardDecodePart21 s profile off h21
  · exact blsfpmulstandardDecodePart22 s profile off h22
  · exact blsfpmulstandardDecodePart23 s profile off h23
  · exact blsfpmulstandardDecodePart24 s profile off h24
  · exact blsfpmulstandardDecodePart25 s profile off h25
  · exact blsfpmulstandardDecodePart26 s profile off h26
  · exact blsfpmulstandardDecodePart27 s profile off h27
  · exact blsfpmulstandardDecodePart28 s profile off h28
  · exact blsfpmulstandardDecodePart29 s profile off h29
  · exact blsfpmulstandardDecodePart30 s profile off h30
  · exact blsfpmulstandardDecodePart31 s profile off h31
  · exact blsfpmulstandardDecodePart32 s profile off h32
  · exact blsfpmulstandardDecodePart33 s profile off h33
  · exact blsfpmulstandardDecodePart34 s profile off h34
  · exact blsfpmulstandardDecodePart35 s profile off h35
  · exact blsfpmulstandardDecodePart36 s profile off h36
  · exact blsfpmulstandardDecodePart37 s profile off h37
  · exact blsfpmulstandardDecodePart38 s profile off h38
  · exact blsfpmulstandardDecodePart39 s profile off h39
  · exact blsfpmulstandardDecodePart40 s profile off h40

#print axioms blsfpmulstandardDecodeStartsComplete
#print axioms blsfpmulstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
