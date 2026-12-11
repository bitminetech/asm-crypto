import Models.X25519MulStandardImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_176 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 176 := by
  sail_decode16 (0x72c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 176)

private theorem mul_agrees_177 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 177 := by
  sail_decode32 (0x31287b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 177)

private theorem mul_agrees_178 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 178 := by
  sail_decode32 (0x312b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 178)

private theorem mul_agrees_179 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 179 := by
  sail_decode16 (0x97f2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 179)

private theorem mul_agrees_180 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 180 := by
  sail_decode32 (0x1c7be33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 180)

private theorem mul_agrees_181 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 181 := by
  sail_decode16 (0x9e1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 181)

private theorem mul_agrees_182 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 182 := by
  sail_decode16 (0x72e2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 182)

private theorem mul_agrees_183 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 183 := by
  sail_decode32 (0x3128833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 183)

private theorem mul_agrees_184 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 184 := by
  sail_decode32 (0x312b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 184)

private theorem mul_agrees_185 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 185 := by
  sail_decode16 (0x9872#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 185)

private theorem mul_agrees_186 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 186 := by
  sail_decode32 (0x1c83e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 186)

private theorem mul_agrees_187 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 187 := by
  sail_decode16 (0x9e1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 187)

private theorem mul_agrees_188 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 188 := by
  sail_decode16 (0x4e81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 188)

private theorem mul_agrees_189 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 189 := by
  sail_decode16 (0x6282#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 189)

private theorem mul_agrees_190 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 190 := by
  sail_decode16 (0x9696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 190)

private theorem mul_agrees_191 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 191 := by
  sail_decode32 (0x56b3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 191)

def x25519MulStandardStarts11 : List Nat := [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]

theorem x25519MulStandardDecodePart11 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStandardStarts11) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  simp only [x25519MulStandardStarts11, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_176 s profile
  · exact mul_agrees_177 s profile
  · exact mul_agrees_178 s profile
  · exact mul_agrees_179 s profile
  · exact mul_agrees_180 s profile
  · exact mul_agrees_181 s profile
  · exact mul_agrees_182 s profile
  · exact mul_agrees_183 s profile
  · exact mul_agrees_184 s profile
  · exact mul_agrees_185 s profile
  · exact mul_agrees_186 s profile
  · exact mul_agrees_187 s profile
  · exact mul_agrees_188 s profile
  · exact mul_agrees_189 s profile
  · exact mul_agrees_190 s profile
  · exact mul_agrees_191 s profile

end Crypto.RISCV64.SailPort
