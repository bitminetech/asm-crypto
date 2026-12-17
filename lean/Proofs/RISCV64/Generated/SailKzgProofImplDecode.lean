import Proofs.RISCV64.Generated.SailKzgProofImplDecode.Part0
import Proofs.RISCV64.Generated.SailKzgProofImplDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgProofImplStarts : List Nat := kzgproofimplDecodeStarts0 ++ (kzgproofimplDecodeStarts1)

theorem kzgproofimplDecodeStartsComplete : some (List.range Crypto.Kzg.ProofImpl.Image.riscvInstructions.length) = some checkedKzgProofImplStarts := by
  decide +kernel

theorem kzgproofimplDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgProofImplStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.ProofImpl.Image.riscvInstructions) s off := by
  simp only [checkedKzgProofImplStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgproofimplDecodePart0 s profile off h0
  · exact kzgproofimplDecodePart1 s profile off h1

#print axioms kzgproofimplDecodeStartsComplete
#print axioms kzgproofimplDecodeAtStarts

end Crypto.RISCV64.SailPort
