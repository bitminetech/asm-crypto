import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part0
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part1
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part2
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part3
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part4
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part5
import Proofs.RISCV64.Generated.SailBlsMillerLoopDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsMillerLoopStarts : List Nat := blsmillerloopDecodeStarts0 ++ (blsmillerloopDecodeStarts1 ++ (blsmillerloopDecodeStarts2 ++ (blsmillerloopDecodeStarts3 ++ (blsmillerloopDecodeStarts4 ++ (blsmillerloopDecodeStarts5 ++ (blsmillerloopDecodeStarts6))))))

theorem blsmillerloopDecodeStartsComplete : some (List.range Crypto.BlsMillerLoop.Image.riscvInstructions.length) = some checkedBlsMillerLoopStarts := by
  decide +kernel

theorem blsmillerloopDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsMillerLoopStarts) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s off := by
  simp only [checkedBlsMillerLoopStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsmillerloopDecodePart0 s profile off h0
  · exact blsmillerloopDecodePart1 s profile off h1
  · exact blsmillerloopDecodePart2 s profile off h2
  · exact blsmillerloopDecodePart3 s profile off h3
  · exact blsmillerloopDecodePart4 s profile off h4
  · exact blsmillerloopDecodePart5 s profile off h5
  · exact blsmillerloopDecodePart6 s profile off h6

#print axioms blsmillerloopDecodeStartsComplete
#print axioms blsmillerloopDecodeAtStarts

end Crypto.RISCV64.SailPort
