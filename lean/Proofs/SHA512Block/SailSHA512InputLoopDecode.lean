import Proofs.SHA512Block.SailSHA512InputLoopDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512InputLoopStarts : List Nat := sha512inputloopDecodeStarts0

theorem sha512inputloopDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.inputLoopImage.length) = some checkedSHA512InputLoopStarts := by
  decide +kernel

theorem sha512inputloopDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512InputLoopStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.inputLoopImage) s off := by
  exact sha512inputloopDecodePart0 s profile off h

#print axioms sha512inputloopDecodeStartsComplete
#print axioms sha512inputloopDecodeAtStarts

end Crypto.RISCV64.SailPort
