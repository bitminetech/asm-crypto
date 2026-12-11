import Models.X25519MulStandardImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 32 := by
  sail_decode32 (0x31702b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 32)

private theorem mul_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 33 := by
  sail_decode32 (0x3173333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 33)

private theorem mul_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 34 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 34)

private theorem mul_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 35 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 35)

private theorem mul_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 36 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 36)

private theorem mul_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 37 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 37)

private theorem mul_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 38 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 38)

private theorem mul_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 39 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 39)

private theorem mul_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 40 := by
  sail_decode16 (0xe476#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 40)

private theorem mul_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 41 := by
  sail_decode16 (0x8efa#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 41)

private theorem mul_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 42 := by
  sail_decode16 (0x8f7e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 42)

private theorem mul_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 43 := by
  sail_decode16 (0x4f81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 43)

private theorem mul_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 44 := by
  sail_decode32 (0x2b682b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 44)

private theorem mul_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 45 := by
  sail_decode32 (0x2b6b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 45)

private theorem mul_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 46 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 46)

private theorem mul_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 47 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 47)

def x25519MulStandardStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem x25519MulStandardDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStandardStarts2) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  simp only [x25519MulStandardStarts2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_32 s profile
  · exact mul_agrees_33 s profile
  · exact mul_agrees_34 s profile
  · exact mul_agrees_35 s profile
  · exact mul_agrees_36 s profile
  · exact mul_agrees_37 s profile
  · exact mul_agrees_38 s profile
  · exact mul_agrees_39 s profile
  · exact mul_agrees_40 s profile
  · exact mul_agrees_41 s profile
  · exact mul_agrees_42 s profile
  · exact mul_agrees_43 s profile
  · exact mul_agrees_44 s profile
  · exact mul_agrees_45 s profile
  · exact mul_agrees_46 s profile
  · exact mul_agrees_47 s profile

end Crypto.RISCV64.SailPort
