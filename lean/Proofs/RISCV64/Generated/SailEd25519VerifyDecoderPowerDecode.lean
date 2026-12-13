import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode.Part3
import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519VerifyDecoderPowerStarts : List Nat := ed25519verifydecoderpowerDecodeStarts0 ++ (ed25519verifydecoderpowerDecodeStarts1 ++ (ed25519verifydecoderpowerDecodeStarts2 ++ (ed25519verifydecoderpowerDecodeStarts3 ++ (ed25519verifydecoderpowerDecodeStarts4))))

theorem ed25519verifydecoderpowerDecodeStartsComplete : some (List.range Crypto.Ed25519.FePow.RISCV64.instructions.length) = some checkedEd25519VerifyDecoderPowerStarts := by
  decide +kernel

theorem ed25519verifydecoderpowerDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519VerifyDecoderPowerStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s off := by
  simp only [checkedEd25519VerifyDecoderPowerStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact ed25519verifydecoderpowerDecodePart0 s profile off h0
  · exact ed25519verifydecoderpowerDecodePart1 s profile off h1
  · exact ed25519verifydecoderpowerDecodePart2 s profile off h2
  · exact ed25519verifydecoderpowerDecodePart3 s profile off h3
  · exact ed25519verifydecoderpowerDecodePart4 s profile off h4

#print axioms ed25519verifydecoderpowerDecodeStartsComplete
#print axioms ed25519verifydecoderpowerDecodeAtStarts

end Crypto.RISCV64.SailPort
