import Proofs.SHA512Block.SailSHA512FeedForwardDecode.Part0
import Proofs.SHA512Block.SailSHA512FeedForwardDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512FeedForwardStarts : List Nat := sha512feedforwardDecodeStarts0 ++ (sha512feedforwardDecodeStarts1)

theorem sha512feedforwardDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.feedForwardImage.length) = some checkedSHA512FeedForwardStarts := by
  decide +kernel

theorem sha512feedforwardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512FeedForwardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.feedForwardImage) s off := by
  simp only [checkedSHA512FeedForwardStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact sha512feedforwardDecodePart0 s profile off h0
  · exact sha512feedforwardDecodePart1 s profile off h1

#print axioms sha512feedforwardDecodeStartsComplete
#print axioms sha512feedforwardDecodeAtStarts

end Crypto.RISCV64.SailPort
