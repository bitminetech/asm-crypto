import Proofs.RISCV64.Generated.SailBlsKeyCacheFillDecode.Part0
import Proofs.RISCV64.Generated.SailBlsKeyCacheFillDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsKeyCacheFillStarts : List Nat := blskeycachefillDecodeStarts0 ++ (blskeycachefillDecodeStarts1)

theorem blskeycachefillDecodeStartsComplete : some (List.range Crypto.BlsKeyCacheFill.Image.riscvInstructions.length) = some checkedBlsKeyCacheFillStarts := by
  decide +kernel

theorem blskeycachefillDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsKeyCacheFillStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsKeyCacheFill.Image.riscvInstructions) s off := by
  simp only [checkedBlsKeyCacheFillStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blskeycachefillDecodePart0 s profile off h0
  · exact blskeycachefillDecodePart1 s profile off h1

#print axioms blskeycachefillDecodeStartsComplete
#print axioms blskeycachefillDecodeAtStarts

end Crypto.RISCV64.SailPort
