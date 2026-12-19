import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part0
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part1
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part2
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part3
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part4
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part5
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part6
import Proofs.RISCV64.Generated.SailP256VerifyDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256VerifyStarts : List Nat := p256verifyDecodeStarts0 ++ (p256verifyDecodeStarts1 ++ (p256verifyDecodeStarts2 ++ (p256verifyDecodeStarts3 ++ (p256verifyDecodeStarts4 ++ (p256verifyDecodeStarts5 ++ (p256verifyDecodeStarts6 ++ (p256verifyDecodeStarts7)))))))

theorem p256verifyDecodeStartsComplete : some (List.range Crypto.P256.VerifyImage.RISCV64.instructions.length) = some checkedP256VerifyStarts := by
  decide +kernel

theorem p256verifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256VerifyStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.VerifyImage.RISCV64.instructions) s off := by
  simp only [checkedP256VerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact p256verifyDecodePart0 s profile off h0
  · exact p256verifyDecodePart1 s profile off h1
  · exact p256verifyDecodePart2 s profile off h2
  · exact p256verifyDecodePart3 s profile off h3
  · exact p256verifyDecodePart4 s profile off h4
  · exact p256verifyDecodePart5 s profile off h5
  · exact p256verifyDecodePart6 s profile off h6
  · exact p256verifyDecodePart7 s profile off h7

#print axioms p256verifyDecodeStartsComplete
#print axioms p256verifyDecodeAtStarts

end Crypto.RISCV64.SailPort
