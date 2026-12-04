import Models.RISCV64SailDecodePoly
import Models.P256ModMulImage

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_177 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x177 := by
  sail_decode32 (0x132c2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x177)

private theorem agrees_178 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x178 := by
  sail_decode32 (0x67c9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x178)

private theorem agrees_179 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x179 := by
  sail_decode32 (0x129f9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x179)

private theorem agrees_17a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17a := by
  sail_decode32 (0x1334333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17a)

private theorem agrees_17b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17b := by
  sail_decode32 (0x7849b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17b)

private theorem agrees_17c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17c := by
  sail_decode32 (0x129f9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17c)

private theorem agrees_17d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17d := by
  sail_decode32 (0x133c3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17d)

private theorem agrees_17e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17e := by
  sail_decode32 (0x1c8c9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17e)

private theorem agrees_17f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x17f := by
  sail_decode32 (0x129f9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x17f)

private theorem agrees_180 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x180 := by
  sail_decode32 (0x13e4e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x180)

private theorem agrees_181 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x181 := by
  sail_decode32 (0x553023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x181)

private theorem agrees_182 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x182 := by
  sail_decode32 (0x653423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x182)

private theorem agrees_183 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x183 := by
  sail_decode32 (0x753823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x183)

private theorem agrees_184 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x184 := by
  sail_decode32 (0x1c53c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x184)

private theorem agrees_185 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x185 := by
  sail_decode16 (0x6402#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x185)

private theorem agrees_186 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x186 := by
  sail_decode16 (0x64a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x186)

private theorem agrees_187 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x187 := by
  sail_decode16 (0x6942#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x187)

private theorem agrees_188 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x188 := by
  sail_decode16 (0x69e2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x188)

private theorem agrees_189 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x189 := by
  sail_decode16 (0x6105#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x189)

private theorem agrees_18a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s 0x18a := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions[idx]!) 0x18a)

def p256modmulDecodeStarts5 : List Nat := [0x177, 0x178, 0x179, 0x17a, 0x17b, 0x17c, 0x17d, 0x17e, 0x17f, 0x180, 0x181, 0x182, 0x183, 0x184, 0x185, 0x186, 0x187, 0x188, 0x189, 0x18a]

theorem p256modmulDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256modmulDecodeStarts5) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_177 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_178 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_179 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_17f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_180 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_181 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_182 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_183 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_184 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_185 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_186 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_187 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_188 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_189 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s) (agrees_18a s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
