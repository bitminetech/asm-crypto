import Models.RISCV64SailDecodePoly
import Models.P256PointAddImage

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

private theorem agrees_12c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x12c := by
  sail_decode16 (0x62b2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x12c)

private theorem agrees_12d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x12d := by
  sail_decode32 (0x454b423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x12d)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x12e := by
  sail_decode16 (0x62d2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x12e)

private theorem agrees_12f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x12f := by
  sail_decode32 (0x454b823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x12f)

private theorem agrees_130 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x130 := by
  sail_decode16 (0x62f2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x130)

private theorem agrees_131 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x131 := by
  sail_decode32 (0x454bc23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x131)

private theorem agrees_132 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x132 := by
  sail_decode16 (0x609e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x132)

private theorem agrees_133 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x133 := by
  sail_decode16 (0x643e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x133)

private theorem agrees_134 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x134 := by
  sail_decode16 (0x64de#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x134)

private theorem agrees_135 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x135 := by
  sail_decode16 (0x697e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x135)

private theorem agrees_136 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x136 := by
  sail_decode16 (0x799e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x136)

private theorem agrees_137 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x137 := by
  sail_decode16 (0x7a3e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x137)

private theorem agrees_138 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x138 := by
  sail_decode16 (0x7ade#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x138)

private theorem agrees_139 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x139 := by
  sail_decode16 (0x7b7e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x139)

private theorem agrees_13a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13a := by
  sail_decode32 (0x20013b83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13a)

private theorem agrees_13b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13b := by
  sail_decode32 (0x20813c03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13b)

private theorem agrees_13c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13c := by
  sail_decode32 (0x21013c83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13c)

private theorem agrees_13d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13d := by
  sail_decode32 (0x21813d03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13d)

private theorem agrees_13e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13e := by
  sail_decode32 (0x22013d83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13e)

private theorem agrees_13f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x13f := by
  sail_decode32 (0x23010113#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x13f)

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s 0x140 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions[idx]!) 0x140)

def p256pointaddDecodeStarts4 : List Nat := [0x12c, 0x12d, 0x12e, 0x12f, 0x130, 0x131, 0x132, 0x133, 0x134, 0x135, 0x136, 0x137, 0x138, 0x139, 0x13a, 0x13b, 0x13c, 0x13d, 0x13e, 0x13f, 0x140]

theorem p256pointaddDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256pointaddDecodeStarts4) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_12c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_12d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_12e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_12f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_130 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_131 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_132 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_133 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_134 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_135 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_136 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_137 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_138 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_139 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_13f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s) (agrees_140 s profile) (
      (by simp))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
