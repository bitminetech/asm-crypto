import Proofs.SHA512Block.SailSHA512RoundEntryDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512RoundEntryStarts : List Nat := sha512roundentryDecodeStarts0

theorem sha512roundentryDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.roundEntryImage.length) = some checkedSHA512RoundEntryStarts := by
  decide +kernel

theorem sha512roundentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512RoundEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.roundEntryImage) s off := by
  exact sha512roundentryDecodePart0 s profile off h

#print axioms sha512roundentryDecodeStartsComplete
#print axioms sha512roundentryDecodeAtStarts

end Crypto.RISCV64.SailPort
