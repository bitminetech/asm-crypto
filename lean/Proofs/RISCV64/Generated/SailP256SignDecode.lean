import Proofs.RISCV64.Generated.SailP256SignDecode.Part0
import Proofs.RISCV64.Generated.SailP256SignDecode.Part1
import Proofs.RISCV64.Generated.SailP256SignDecode.Part2
import Proofs.RISCV64.Generated.SailP256SignDecode.Part3
import Proofs.RISCV64.Generated.SailP256SignDecode.Part4
import Proofs.RISCV64.Generated.SailP256SignDecode.Part5
import Proofs.RISCV64.Generated.SailP256SignDecode.Part6
import Proofs.RISCV64.Generated.SailP256SignDecode.Part7
import Proofs.RISCV64.Generated.SailP256SignDecode.Part8
import Proofs.RISCV64.Generated.SailP256SignDecode.Part9
import Proofs.RISCV64.Generated.SailP256SignDecode.Part10
import Proofs.RISCV64.Generated.SailP256SignDecode.Part11

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256SignStarts : List Nat := p256signDecodeStarts0 ++ (p256signDecodeStarts1 ++ (p256signDecodeStarts2 ++ (p256signDecodeStarts3 ++ (p256signDecodeStarts4 ++ (p256signDecodeStarts5 ++ (p256signDecodeStarts6 ++ (p256signDecodeStarts7 ++ (p256signDecodeStarts8 ++ (p256signDecodeStarts9 ++ (p256signDecodeStarts10 ++ (p256signDecodeStarts11)))))))))))

theorem p256signDecodeStartsComplete : some (List.range Crypto.P256.SignImage.RISCV64.instructions.length) = some checkedP256SignStarts := by
  decide +kernel

theorem p256signDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256SignStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s off := by
  simp only [checkedP256SignStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact p256signDecodePart0 s profile off h0
  · exact p256signDecodePart1 s profile off h1
  · exact p256signDecodePart2 s profile off h2
  · exact p256signDecodePart3 s profile off h3
  · exact p256signDecodePart4 s profile off h4
  · exact p256signDecodePart5 s profile off h5
  · exact p256signDecodePart6 s profile off h6
  · exact p256signDecodePart7 s profile off h7
  · exact p256signDecodePart8 s profile off h8
  · exact p256signDecodePart9 s profile off h9
  · exact p256signDecodePart10 s profile off h10
  · exact p256signDecodePart11 s profile off h11

#print axioms p256signDecodeStartsComplete
#print axioms p256signDecodeAtStarts

end Crypto.RISCV64.SailPort
