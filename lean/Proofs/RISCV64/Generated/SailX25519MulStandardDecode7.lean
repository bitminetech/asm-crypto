import Models.X25519MulStandardImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_112 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 112 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 112)

private theorem mul_agrees_113 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 113 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 113)

private theorem mul_agrees_114 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 114 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 114)

private theorem mul_agrees_115 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 115 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 115)

private theorem mul_agrees_116 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 116 := by
  sail_decode32 (0x2b782b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 116)

private theorem mul_agrees_117 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 117 := by
  sail_decode32 (0x2b7b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 117)

private theorem mul_agrees_118 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 118 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 118)

private theorem mul_agrees_119 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 119 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 119)

private theorem mul_agrees_120 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 120 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 120)

private theorem mul_agrees_121 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 121 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 121)

private theorem mul_agrees_122 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 122 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 122)

private theorem mul_agrees_123 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 123 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 123)

private theorem mul_agrees_124 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 124 := by
  sail_decode32 (0x2a802b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 124)

private theorem mul_agrees_125 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 125 := by
  sail_decode32 (0x2a83333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 125)

private theorem mul_agrees_126 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 126 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 126)

private theorem mul_agrees_127 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 127 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 127)

def x25519MulStandardStarts7 : List Nat := [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

theorem x25519MulStandardDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStandardStarts7) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  simp only [x25519MulStandardStarts7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_112 s profile
  · exact mul_agrees_113 s profile
  · exact mul_agrees_114 s profile
  · exact mul_agrees_115 s profile
  · exact mul_agrees_116 s profile
  · exact mul_agrees_117 s profile
  · exact mul_agrees_118 s profile
  · exact mul_agrees_119 s profile
  · exact mul_agrees_120 s profile
  · exact mul_agrees_121 s profile
  · exact mul_agrees_122 s profile
  · exact mul_agrees_123 s profile
  · exact mul_agrees_124 s profile
  · exact mul_agrees_125 s profile
  · exact mul_agrees_126 s profile
  · exact mul_agrees_127 s profile

end Crypto.RISCV64.SailPort
