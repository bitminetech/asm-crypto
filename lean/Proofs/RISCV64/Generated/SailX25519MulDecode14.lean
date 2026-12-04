import Models.X25519MulImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_224 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 224 := by
  sail_decode16 (0x9696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 224)

private theorem mul_agrees_225 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 225 := by
  sail_decode16 (0xe114#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 225)

private theorem mul_agrees_226 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 226 := by
  sail_decode16 (0xe518#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 226)

private theorem mul_agrees_227 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 227 := by
  sail_decode16 (0xe91c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 227)

private theorem mul_agrees_228 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 228 := by
  sail_decode32 (0x1053c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 228)

private theorem mul_agrees_229 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 229 := by
  sail_decode16 (0x6121#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 229)

private theorem mul_agrees_230 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s 230 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions[idx]!) 230)

def x25519MulStarts14 : List Nat := [224, 225, 226, 227, 228, 229, 230]

theorem x25519MulDecodePart14 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStarts14) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s i := by
  simp only [x25519MulStarts14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_224 s profile
  · exact mul_agrees_225 s profile
  · exact mul_agrees_226 s profile
  · exact mul_agrees_227 s profile
  · exact mul_agrees_228 s profile
  · exact mul_agrees_229 s profile
  · exact mul_agrees_230 s profile

end Crypto.RISCV64.SailPort
