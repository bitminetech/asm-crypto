import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part6
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part7
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part8
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part9
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part10
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part11
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part12
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part13
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part14
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part15
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part16
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part17
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part18
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part19
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part20
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part21
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part22
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part23
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part24
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part25
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part26
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part27
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part28
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part29
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part30
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part31
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part32
import Proofs.RISCV64.Generated.SailKzgFrMulDecode.Part33

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrMulStarts : List Nat := kzgfrmulDecodeStarts0 ++ (kzgfrmulDecodeStarts1 ++ (kzgfrmulDecodeStarts2 ++ (kzgfrmulDecodeStarts3 ++ (kzgfrmulDecodeStarts4 ++ (kzgfrmulDecodeStarts5 ++ (kzgfrmulDecodeStarts6 ++ (kzgfrmulDecodeStarts7 ++ (kzgfrmulDecodeStarts8 ++ (kzgfrmulDecodeStarts9 ++ (kzgfrmulDecodeStarts10 ++ (kzgfrmulDecodeStarts11 ++ (kzgfrmulDecodeStarts12 ++ (kzgfrmulDecodeStarts13 ++ (kzgfrmulDecodeStarts14 ++ (kzgfrmulDecodeStarts15 ++ (kzgfrmulDecodeStarts16 ++ (kzgfrmulDecodeStarts17 ++ (kzgfrmulDecodeStarts18 ++ (kzgfrmulDecodeStarts19 ++ (kzgfrmulDecodeStarts20 ++ (kzgfrmulDecodeStarts21 ++ (kzgfrmulDecodeStarts22 ++ (kzgfrmulDecodeStarts23 ++ (kzgfrmulDecodeStarts24 ++ (kzgfrmulDecodeStarts25 ++ (kzgfrmulDecodeStarts26 ++ (kzgfrmulDecodeStarts27 ++ (kzgfrmulDecodeStarts28 ++ (kzgfrmulDecodeStarts29 ++ (kzgfrmulDecodeStarts30 ++ (kzgfrmulDecodeStarts31 ++ (kzgfrmulDecodeStarts32 ++ (kzgfrmulDecodeStarts33)))))))))))))))))))))))))))))))))

theorem kzgfrmulDecodeStartsComplete : some (List.range Crypto.Kzg.FrMul.riscvInstructions.length) = some checkedKzgFrMulStarts := by
  decide +kernel

theorem kzgfrmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrMulStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s off := by
  simp only [checkedKzgFrMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33
  · exact kzgfrmulDecodePart0 s profile off h0
  · exact kzgfrmulDecodePart1 s profile off h1
  · exact kzgfrmulDecodePart2 s profile off h2
  · exact kzgfrmulDecodePart3 s profile off h3
  · exact kzgfrmulDecodePart4 s profile off h4
  · exact kzgfrmulDecodePart5 s profile off h5
  · exact kzgfrmulDecodePart6 s profile off h6
  · exact kzgfrmulDecodePart7 s profile off h7
  · exact kzgfrmulDecodePart8 s profile off h8
  · exact kzgfrmulDecodePart9 s profile off h9
  · exact kzgfrmulDecodePart10 s profile off h10
  · exact kzgfrmulDecodePart11 s profile off h11
  · exact kzgfrmulDecodePart12 s profile off h12
  · exact kzgfrmulDecodePart13 s profile off h13
  · exact kzgfrmulDecodePart14 s profile off h14
  · exact kzgfrmulDecodePart15 s profile off h15
  · exact kzgfrmulDecodePart16 s profile off h16
  · exact kzgfrmulDecodePart17 s profile off h17
  · exact kzgfrmulDecodePart18 s profile off h18
  · exact kzgfrmulDecodePart19 s profile off h19
  · exact kzgfrmulDecodePart20 s profile off h20
  · exact kzgfrmulDecodePart21 s profile off h21
  · exact kzgfrmulDecodePart22 s profile off h22
  · exact kzgfrmulDecodePart23 s profile off h23
  · exact kzgfrmulDecodePart24 s profile off h24
  · exact kzgfrmulDecodePart25 s profile off h25
  · exact kzgfrmulDecodePart26 s profile off h26
  · exact kzgfrmulDecodePart27 s profile off h27
  · exact kzgfrmulDecodePart28 s profile off h28
  · exact kzgfrmulDecodePart29 s profile off h29
  · exact kzgfrmulDecodePart30 s profile off h30
  · exact kzgfrmulDecodePart31 s profile off h31
  · exact kzgfrmulDecodePart32 s profile off h32
  · exact kzgfrmulDecodePart33 s profile off h33

#print axioms kzgfrmulDecodeStartsComplete
#print axioms kzgfrmulDecodeAtStarts

end Crypto.RISCV64.SailPort
