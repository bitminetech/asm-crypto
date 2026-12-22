import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part3
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part4
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part5
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part6
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1VerifyStarts : List Nat := secp256k1verifyDecodeStarts0 ++ (secp256k1verifyDecodeStarts1 ++ (secp256k1verifyDecodeStarts2 ++ (secp256k1verifyDecodeStarts3 ++ (secp256k1verifyDecodeStarts4 ++ (secp256k1verifyDecodeStarts5 ++ (secp256k1verifyDecodeStarts6 ++ (secp256k1verifyDecodeStarts7)))))))

theorem secp256k1verifyDecodeStartsComplete : some (List.range Crypto.Secp256k1.VerifyImage.RISCV64.instructions.length) = some checkedSecp256k1VerifyStarts := by
  decide +kernel

theorem secp256k1verifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1VerifyStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1VerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact secp256k1verifyDecodePart0 s profile off h0
  · exact secp256k1verifyDecodePart1 s profile off h1
  · exact secp256k1verifyDecodePart2 s profile off h2
  · exact secp256k1verifyDecodePart3 s profile off h3
  · exact secp256k1verifyDecodePart4 s profile off h4
  · exact secp256k1verifyDecodePart5 s profile off h5
  · exact secp256k1verifyDecodePart6 s profile off h6
  · exact secp256k1verifyDecodePart7 s profile off h7

#print axioms secp256k1verifyDecodeStartsComplete
#print axioms secp256k1verifyDecodeAtStarts

end Crypto.RISCV64.SailPort
