import Proofs.RISCV64.Generated.SailPoly1305EmitDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305EmitStarts : List Nat := poly1305emitDecodeStarts0

theorem poly1305emitDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.emitInstructions.length) = some checkedPoly1305EmitStarts := by
  decide +kernel

theorem poly1305emitDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305EmitStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.emitInstructions) s off := by
  exact poly1305emitDecodePart0 s profile off h

#print axioms poly1305emitDecodeStartsComplete
#print axioms poly1305emitDecodeAtStarts

end Crypto.RISCV64.SailPort
