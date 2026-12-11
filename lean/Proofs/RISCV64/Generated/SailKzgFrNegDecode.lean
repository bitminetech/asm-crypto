import Proofs.RISCV64.Generated.SailKzgFrNegDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrNegStarts : List Nat := kzgfrnegDecodeStarts0

theorem kzgfrnegDecodeStartsComplete : some (List.range Crypto.KzgFrNeg.riscvInstructions.length) = some checkedKzgFrNegStarts := by
  decide +kernel

theorem kzgfrnegDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrNegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s off := by
  exact kzgfrnegDecodePart0 s profile off h

#print axioms kzgfrnegDecodeStartsComplete
#print axioms kzgfrnegDecodeAtStarts

end Crypto.RISCV64.SailPort
