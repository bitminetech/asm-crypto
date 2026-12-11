import Models.X25519MulStandardImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem mul_agrees_192 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 192 := by
  sail_decode16 (0x96f6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 192)

private theorem mul_agrees_193 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 193 := by
  sail_decode32 (0x1d6beb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 193)

private theorem mul_agrees_194 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 194 := by
  sail_decode32 (0x7eeeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 194)

private theorem mul_agrees_195 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 195 := by
  sail_decode16 (0x62a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 195)

private theorem mul_agrees_196 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 196 := by
  sail_decode16 (0x9716#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 196)

private theorem mul_agrees_197 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 197 := by
  sail_decode32 (0x5733b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 197)

private theorem mul_agrees_198 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 198 := by
  sail_decode16 (0x9776#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 198)

private theorem mul_agrees_199 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 199 := by
  sail_decode32 (0x1d73eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 199)

private theorem mul_agrees_200 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 200 := by
  sail_decode32 (0x7eeeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 200)

private theorem mul_agrees_201 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 201 := by
  sail_decode16 (0x62c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 201)

private theorem mul_agrees_202 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 202 := by
  sail_decode16 (0x9796#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 202)

private theorem mul_agrees_203 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 203 := by
  sail_decode32 (0x57b3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 203)

private theorem mul_agrees_204 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 204 := by
  sail_decode16 (0x97f6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 204)

private theorem mul_agrees_205 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 205 := by
  sail_decode32 (0x1d7beb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 205)

private theorem mul_agrees_206 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 206 := by
  sail_decode32 (0x7eeeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 206)

private theorem mul_agrees_207 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s 207 := by
  sail_decode16 (0x62e2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions[idx]!) 207)

def x25519MulStandardStarts12 : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]

theorem x25519MulStandardDecodePart12 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ x25519MulStandardStarts12) : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  simp only [x25519MulStandardStarts12, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_agrees_192 s profile
  · exact mul_agrees_193 s profile
  · exact mul_agrees_194 s profile
  · exact mul_agrees_195 s profile
  · exact mul_agrees_196 s profile
  · exact mul_agrees_197 s profile
  · exact mul_agrees_198 s profile
  · exact mul_agrees_199 s profile
  · exact mul_agrees_200 s profile
  · exact mul_agrees_201 s profile
  · exact mul_agrees_202 s profile
  · exact mul_agrees_203 s profile
  · exact mul_agrees_204 s profile
  · exact mul_agrees_205 s profile
  · exact mul_agrees_206 s profile
  · exact mul_agrees_207 s profile

end Crypto.RISCV64.SailPort
