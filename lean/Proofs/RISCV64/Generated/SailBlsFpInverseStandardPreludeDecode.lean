import Proofs.RISCV64.Generated.SailBlsFpInverseStandardPreludeDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpInverseStandardPreludeStarts : List Nat := blsfpinversestandardpreludeDecodeStarts0

theorem blsfpinversestandardpreludeDecodeStartsComplete : some (List.range Crypto.BlsFpInverse.RISCV64.Standard.preludeImage.length) = some checkedBlsFpInverseStandardPreludeStarts := by
  decide +kernel

theorem blsfpinversestandardpreludeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpInverseStandardPreludeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpInverse.RISCV64.Standard.preludeImage) s off := by
  exact blsfpinversestandardpreludeDecodePart0 s profile off h

#print axioms blsfpinversestandardpreludeDecodeStartsComplete
#print axioms blsfpinversestandardpreludeDecodeAtStarts

end Crypto.RISCV64.SailPort
