import Models.X25519MulStandardImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 48 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 48)

private theorem mul_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 49 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 49)

private theorem mul_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 50 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 50)

private theorem mul_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 51 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 51)

private theorem mul_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 52 := by
  sail_decode32 (0x2a702b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 52)

private theorem mul_agrees_53 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 53 := by
  sail_decode32 (0x2a73333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 53)

private theorem mul_agrees_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 54 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 54)

private theorem mul_agrees_55 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 55 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 55)

private theorem mul_agrees_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 56 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 56)

private theorem mul_agrees_57 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 57 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 57)

private theorem mul_agrees_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 58 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 58)

private theorem mul_agrees_59 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 59 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 59)

private theorem mul_agrees_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 60 := by
  sail_decode32 (0x31782b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 60)

private theorem mul_agrees_61 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 61 := by
  sail_decode32 (0x317b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 61)

private theorem mul_agrees_62 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 62 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 62)

private theorem mul_agrees_63 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 63 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 63)

def x25519MulStandardStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem x25519MulStandardDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStandardStarts3) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  simp only [x25519MulStandardStarts3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_48 s profile
  · exact mul_agrees_49 s profile
  · exact mul_agrees_50 s profile
  · exact mul_agrees_51 s profile
  · exact mul_agrees_52 s profile
  · exact mul_agrees_53 s profile
  · exact mul_agrees_54 s profile
  · exact mul_agrees_55 s profile
  · exact mul_agrees_56 s profile
  · exact mul_agrees_57 s profile
  · exact mul_agrees_58 s profile
  · exact mul_agrees_59 s profile
  · exact mul_agrees_60 s profile
  · exact mul_agrees_61 s profile
  · exact mul_agrees_62 s profile
  · exact mul_agrees_63 s profile

end Crypto.RISCV64.SailPort
