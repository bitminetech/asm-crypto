import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part0
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part1
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part2
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part3
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part4
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part5
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part6
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part7
import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519VerifyEntryStarts : List Nat := ed25519verifyentryDecodeStarts0 ++ (ed25519verifyentryDecodeStarts1 ++ (ed25519verifyentryDecodeStarts2 ++ (ed25519verifyentryDecodeStarts3 ++ (ed25519verifyentryDecodeStarts4 ++ (ed25519verifyentryDecodeStarts5 ++ (ed25519verifyentryDecodeStarts6 ++ (ed25519verifyentryDecodeStarts7 ++ (ed25519verifyentryDecodeStarts8))))))))

theorem ed25519verifyentryDecodeStartsComplete : some (List.range Crypto.Ed25519.Verify.RISCV64.image.length) = some checkedEd25519VerifyEntryStarts := by
  decide +kernel

theorem ed25519verifyentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519VerifyEntryStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Verify.RISCV64.image) s off := by
  simp only [checkedEd25519VerifyEntryStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact ed25519verifyentryDecodePart0 s profile off h0
  · exact ed25519verifyentryDecodePart1 s profile off h1
  · exact ed25519verifyentryDecodePart2 s profile off h2
  · exact ed25519verifyentryDecodePart3 s profile off h3
  · exact ed25519verifyentryDecodePart4 s profile off h4
  · exact ed25519verifyentryDecodePart5 s profile off h5
  · exact ed25519verifyentryDecodePart6 s profile off h6
  · exact ed25519verifyentryDecodePart7 s profile off h7
  · exact ed25519verifyentryDecodePart8 s profile off h8

#print axioms ed25519verifyentryDecodeStartsComplete
#print axioms ed25519verifyentryDecodeAtStarts

end Crypto.RISCV64.SailPort
