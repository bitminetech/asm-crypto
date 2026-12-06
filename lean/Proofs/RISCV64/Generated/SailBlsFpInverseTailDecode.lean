import Proofs.RISCV64.Generated.SailBlsFpInverseTailDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpInverseTailStarts : List Nat := blsfpinversetailDecodeStarts0

theorem blsfpinversetailDecodeStartsComplete : some (List.range Crypto.BlsFpInverse.RISCV64.tailImage.length) = some checkedBlsFpInverseTailStarts := by
  decide +kernel

theorem blsfpinversetailDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpInverseTailStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpInverse.RISCV64.tailImage) s off := by
  exact blsfpinversetailDecodePart0 s profile off h

#print axioms blsfpinversetailDecodeStartsComplete
#print axioms blsfpinversetailDecodeAtStarts

end Crypto.RISCV64.SailPort
