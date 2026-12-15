import Proofs.RISCV64.Generated.SailBlsEthAggregatePubkeysDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsEthAggregatePubkeysStarts : List Nat := blsethaggregatepubkeysDecodeStarts0

theorem blsethaggregatepubkeysDecodeStartsComplete : some (List.range Crypto.BlsEthAggregatePubkeys.Image.riscvInstructions.length) = some checkedBlsEthAggregatePubkeysStarts := by
  decide +kernel

theorem blsethaggregatepubkeysDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsEthAggregatePubkeysStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsEthAggregatePubkeys.Image.riscvInstructions) s off := by
  exact blsethaggregatepubkeysDecodePart0 s profile off h

#print axioms blsethaggregatepubkeysDecodeStartsComplete
#print axioms blsethaggregatepubkeysDecodeAtStarts

end Crypto.RISCV64.SailPort
