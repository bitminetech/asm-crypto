import Proofs.RISCV64.Generated.SailKzgFrInverseQualifiedDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrInverseQualifiedStarts : List Nat := kzgfrinversequalifiedDecodeStarts0

theorem kzgfrinversequalifiedDecodeStartsComplete : some (List.range Crypto.Kzg.FrInverse.Qualified.riscvPrefix.length) = some checkedKzgFrInverseQualifiedStarts := by
  decide +kernel

theorem kzgfrinversequalifiedDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrInverseQualifiedStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s off := by
  exact kzgfrinversequalifiedDecodePart0 s profile off h

#print axioms kzgfrinversequalifiedDecodeStartsComplete
#print axioms kzgfrinversequalifiedDecodeAtStarts

end Crypto.RISCV64.SailPort
