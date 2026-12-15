import Proofs.RISCV64.Generated.SailBlsSkToPkDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsSkToPkStarts : List Nat := blssktopkDecodeStarts0

theorem blssktopkDecodeStartsComplete : some (List.range Crypto.BlsSkToPk.Image.riscvInstructions.length) = some checkedBlsSkToPkStarts := by
  decide +kernel

theorem blssktopkDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsSkToPkStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsSkToPk.Image.riscvInstructions) s off := by
  exact blssktopkDecodePart0 s profile off h

#print axioms blssktopkDecodeStartsComplete
#print axioms blssktopkDecodeAtStarts

end Crypto.RISCV64.SailPort
