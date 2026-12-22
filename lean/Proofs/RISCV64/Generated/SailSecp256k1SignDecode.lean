import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part3
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part4
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part5
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part6
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part7
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part8
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part9
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part10
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part11
import Proofs.RISCV64.Generated.SailSecp256k1SignDecode.Part12

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1SignStarts : List Nat := secp256k1signDecodeStarts0 ++ (secp256k1signDecodeStarts1 ++ (secp256k1signDecodeStarts2 ++ (secp256k1signDecodeStarts3 ++ (secp256k1signDecodeStarts4 ++ (secp256k1signDecodeStarts5 ++ (secp256k1signDecodeStarts6 ++ (secp256k1signDecodeStarts7 ++ (secp256k1signDecodeStarts8 ++ (secp256k1signDecodeStarts9 ++ (secp256k1signDecodeStarts10 ++ (secp256k1signDecodeStarts11 ++ (secp256k1signDecodeStarts12))))))))))))

theorem secp256k1signDecodeStartsComplete : some (List.range Crypto.Secp256k1.SignImage.RISCV64.instructions.length) = some checkedSecp256k1SignStarts := by
  decide +kernel

theorem secp256k1signDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1SignStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1SignStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact secp256k1signDecodePart0 s profile off h0
  · exact secp256k1signDecodePart1 s profile off h1
  · exact secp256k1signDecodePart2 s profile off h2
  · exact secp256k1signDecodePart3 s profile off h3
  · exact secp256k1signDecodePart4 s profile off h4
  · exact secp256k1signDecodePart5 s profile off h5
  · exact secp256k1signDecodePart6 s profile off h6
  · exact secp256k1signDecodePart7 s profile off h7
  · exact secp256k1signDecodePart8 s profile off h8
  · exact secp256k1signDecodePart9 s profile off h9
  · exact secp256k1signDecodePart10 s profile off h10
  · exact secp256k1signDecodePart11 s profile off h11
  · exact secp256k1signDecodePart12 s profile off h12

#print axioms secp256k1signDecodeStartsComplete
#print axioms secp256k1signDecodeAtStarts

end Crypto.RISCV64.SailPort
