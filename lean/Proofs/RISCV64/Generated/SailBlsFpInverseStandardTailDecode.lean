import Proofs.RISCV64.Generated.SailBlsFpInverseStandardTailDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpInverseStandardTailStarts : List Nat := blsfpinversestandardtailDecodeStarts0

theorem blsfpinversestandardtailDecodeStartsComplete : some (List.range Crypto.BlsFpInverse.RISCV64.Standard.tailImage.length) = some checkedBlsFpInverseStandardTailStarts := by
  decide +kernel

theorem blsfpinversestandardtailDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpInverseStandardTailStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpInverse.RISCV64.Standard.tailImage) s off := by
  exact blsfpinversestandardtailDecodePart0 s profile off h

#print axioms blsfpinversestandardtailDecodeStartsComplete
#print axioms blsfpinversestandardtailDecodeAtStarts

end Crypto.RISCV64.SailPort
