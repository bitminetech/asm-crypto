import Proofs.RISCV64.Generated.SailBlsG2NegDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2NegStarts : List Nat := blsg2negDecodeStarts0

theorem blsg2negDecodeStartsComplete : some (List.range Crypto.BlsG2Neg.riscvInstructions.length) = some checkedBlsG2NegStarts := by
  decide +kernel

theorem blsg2negDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2NegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG2Neg.riscvInstructions) s off := by
  exact blsg2negDecodePart0 s profile off h

#print axioms blsg2negDecodeStartsComplete
#print axioms blsg2negDecodeAtStarts

end Crypto.RISCV64.SailPort
