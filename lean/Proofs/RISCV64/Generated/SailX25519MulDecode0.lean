import Models.X25519MulImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 0 := by
  sail_decode16 (0x7139#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 0)

private theorem mul_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 1 := by
  sail_decode16 (0x6194#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 1)

private theorem mul_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 2 := by
  sail_decode16 (0x6598#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 2)

private theorem mul_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 3 := by
  sail_decode16 (0x699c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 3)

private theorem mul_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 4 := by
  sail_decode32 (0x185b803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 4)

private theorem mul_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 5 := by
  sail_decode32 (0x63883#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 5)

private theorem mul_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 6 := by
  sail_decode32 (0x1863e03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 6)

private theorem mul_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 7 := by
  sail_decode16 (0x660c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 7)

private theorem mul_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 8 := by
  sail_decode16 (0x6a10#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 8)

private theorem mul_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 9 := by
  sail_decode16 (0x4e81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 9)

private theorem mul_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 10 := by
  sail_decode16 (0x4f01#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 10)

private theorem mul_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 11 := by
  sail_decode16 (0x4f81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 11)

private theorem mul_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 12 := by
  sail_decode32 (0x31682b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 12)

private theorem mul_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 13 := by
  sail_decode32 (0x316b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 13)

private theorem mul_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 14 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 14)

private theorem mul_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 15 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 15)

def x25519MulStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem x25519MulDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStarts0) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s i := by
  simp only [x25519MulStarts0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_0 s profile
  · exact mul_agrees_1 s profile
  · exact mul_agrees_2 s profile
  · exact mul_agrees_3 s profile
  · exact mul_agrees_4 s profile
  · exact mul_agrees_5 s profile
  · exact mul_agrees_6 s profile
  · exact mul_agrees_7 s profile
  · exact mul_agrees_8 s profile
  · exact mul_agrees_9 s profile
  · exact mul_agrees_10 s profile
  · exact mul_agrees_11 s profile
  · exact mul_agrees_12 s profile
  · exact mul_agrees_13 s profile
  · exact mul_agrees_14 s profile
  · exact mul_agrees_15 s profile

end Crypto.RISCV64.SailPort
