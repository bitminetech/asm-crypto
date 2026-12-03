import Proofs.RISCV64.Generated.SailPoly1305MacDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305MacStarts : List Nat := poly1305macDecodeStarts0

theorem poly1305macDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.macInstructions.length) = some checkedPoly1305MacStarts := by
  decide +kernel

theorem poly1305macDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305MacStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.macInstructions) s off := by
  exact poly1305macDecodePart0 s profile off h

#print axioms poly1305macDecodeStartsComplete
#print axioms poly1305macDecodeAtStarts

end Crypto.RISCV64.SailPort
