import Proofs.RISCV64.Generated.SailBlsFpInversePreludeDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpInversePreludeStarts : List Nat := blsfpinversepreludeDecodeStarts0

theorem blsfpinversepreludeDecodeStartsComplete : some (List.range Crypto.BlsFpInverse.RISCV64.preludeImage.length) = some checkedBlsFpInversePreludeStarts := by
  decide +kernel

theorem blsfpinversepreludeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpInversePreludeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpInverse.RISCV64.preludeImage) s off := by
  exact blsfpinversepreludeDecodePart0 s profile off h

#print axioms blsfpinversepreludeDecodeStartsComplete
#print axioms blsfpinversepreludeDecodeAtStarts

end Crypto.RISCV64.SailPort
