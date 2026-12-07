import Models.RISCV64SailDecodePoly
import Models.P256PointLoadImage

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x12c := by
  sail_decode16 (0x7846#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x12c)

private theorem agrees_12d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x12d := by
  sail_decode16 (0x78e6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x12d)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x12e := by
  sail_decode16 (0x6282#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x12e)

private theorem agrees_12f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x12f := by
  sail_decode32 (0x574733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x12f)

private theorem agrees_130 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x130 := by
  sail_decode16 (0x62a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x130)

private theorem agrees_131 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x131 := by
  sail_decode32 (0x57c7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x131)

private theorem agrees_132 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x132 := by
  sail_decode16 (0x62c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x132)

private theorem agrees_133 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x133 := by
  sail_decode32 (0x584833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x133)

private theorem agrees_134 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x134 := by
  sail_decode16 (0x62e2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x134)

private theorem agrees_135 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x135 := by
  sail_decode32 (0x58c8b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x135)

private theorem agrees_136 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x136 := by
  sail_decode16 (0x8f5d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x136)

private theorem agrees_137 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x137 := by
  sail_decode32 (0x1186833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x137)

private theorem agrees_138 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x138 := by
  sail_decode32 (0x1076733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x138)

private theorem agrees_139 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x139 := by
  sail_decode16 (0x4515#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x139)

private theorem agrees_13a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13a := by
  sail_decode16 (0xe311#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13a)

private theorem agrees_13b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13b := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13b)

private theorem agrees_13c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13c := by
  sail_decode16 (0x608a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13c)

private theorem agrees_13d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13d := by
  sail_decode16 (0x642a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13d)

private theorem agrees_13e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13e := by
  sail_decode16 (0x64ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13e)

private theorem agrees_13f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x13f := by
  sail_decode16 (0x696a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x13f)

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x140 := by
  sail_decode16 (0x798a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x140)

private theorem agrees_141 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x141 := by
  sail_decode16 (0x7a2a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x141)

private theorem agrees_142 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x142 := by
  sail_decode16 (0x7aca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x142)

private theorem agrees_143 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x143 := by
  sail_decode16 (0x7b6a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x143)

private theorem agrees_144 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x144 := by
  sail_decode16 (0x6b8e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x144)

private theorem agrees_145 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x145 := by
  sail_decode16 (0x6c2e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x145)

private theorem agrees_146 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x146 := by
  sail_decode16 (0x6cce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x146)

private theorem agrees_147 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x147 := by
  sail_decode16 (0x6d6e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x147)

private theorem agrees_148 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x148 := by
  sail_decode16 (0x7d8e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x148)

private theorem agrees_149 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x149 := by
  sail_decode16 (0x616d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x149)

private theorem agrees_14a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s 0x14a := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions[idx]!) 0x14a)

def p256pointloadDecodeStarts4 : List Nat := [0x12c, 0x12d, 0x12e, 0x12f, 0x130, 0x131, 0x132, 0x133, 0x134, 0x135, 0x136, 0x137, 0x138, 0x139, 0x13a, 0x13b, 0x13c, 0x13d, 0x13e, 0x13f, 0x140, 0x141, 0x142, 0x143, 0x144, 0x145, 0x146, 0x147, 0x148, 0x149, 0x14a]

theorem p256pointloadDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256pointloadDecodeStarts4) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_12c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_12d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_12e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_12f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_130 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_131 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_132 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_133 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_134 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_135 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_136 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_137 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_138 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_139 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_13f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_140 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_141 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_142 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_143 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_144 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_145 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_146 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_147 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_148 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_149 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s) (agrees_14a s profile) (
      (by simp))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
