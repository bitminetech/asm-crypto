import Proofs.KzgCellIndices.Generated.SailKzgCellIndicesWrappedDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgCellIndicesWrappedStarts : List Nat := kzgcellindiceswrappedDecodeStarts0

theorem kzgcellindiceswrappedDecodeStartsComplete : some (List.range Crypto.KzgCellIndices.RISCV64.instructions.length) = some checkedKzgCellIndicesWrappedStarts := by
  decide +kernel

theorem kzgcellindiceswrappedDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgCellIndicesWrappedStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgCellIndices.RISCV64.instructions) s off := by
  exact kzgcellindiceswrappedDecodePart0 s profile off h

#print axioms kzgcellindiceswrappedDecodeStartsComplete
#print axioms kzgcellindiceswrappedDecodeAtStarts

end Crypto.RISCV64.SailPort
