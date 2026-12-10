import Models.RISCV64SailDecodePoly
import Models.Ed25519FeMulImage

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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x0 := by
  sail_decode16 (0x7139#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x1 := by
  sail_decode16 (0x82aa#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x2 := by
  sail_decode16 (0x8532#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x3 := by
  sail_decode16 (0x862e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x4 := by
  sail_decode16 (0x8596#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x5 := by
  sail_decode16 (0x6194#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x6 := by
  sail_decode16 (0x6598#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7 := by
  sail_decode16 (0x699c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x8 := by
  sail_decode32 (0x185b803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x9 := by
  sail_decode32 (0x63883#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xa := by
  sail_decode32 (0x1863e03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xb := by
  sail_decode16 (0x660c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xc := by
  sail_decode16 (0x6a10#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xd := by
  sail_decode16 (0x4e81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe := by
  sail_decode16 (0x4f01#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xf := by
  sail_decode16 (0x4f81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xf)

def ed25519femulDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf]

theorem ed25519femulDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519femulDecodeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_f s profile) (
      (by simp)))))))))))))))))) off h

end Crypto.RISCV64.SailPort
