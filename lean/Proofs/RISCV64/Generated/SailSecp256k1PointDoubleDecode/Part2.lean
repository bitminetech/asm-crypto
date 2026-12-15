import Models.RISCV64SailDecodePoly
import Models.Secp256k1PointDoubleImage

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

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x96 := by
  sail_decode32 (0x454b023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x96)

private theorem agrees_97 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x97 := by
  sail_decode16 (0x62b2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x97)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x98 := by
  sail_decode32 (0x454b423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x98)

private theorem agrees_99 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x99 := by
  sail_decode16 (0x62d2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x99)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9a := by
  sail_decode32 (0x454b823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9a)

private theorem agrees_9b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9b := by
  sail_decode16 (0x62f2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9b)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9c := by
  sail_decode32 (0x454bc23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9c)

private theorem agrees_9d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9d := by
  sail_decode16 (0x7092#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9d)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9e := by
  sail_decode16 (0x7432#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9e)

private theorem agrees_9f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0x9f := by
  sail_decode16 (0x74d2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0x9f)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa0 := by
  sail_decode16 (0x7972#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa0)

private theorem agrees_a1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa1 := by
  sail_decode16 (0x6996#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa1)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa2 := by
  sail_decode16 (0x6a36#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa2)

private theorem agrees_a3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa3 := by
  sail_decode16 (0x6ad6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa3)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa4 := by
  sail_decode16 (0x6b76#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa4)

private theorem agrees_a5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa5 := by
  sail_decode16 (0x7b96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa5)

private theorem agrees_a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa6 := by
  sail_decode16 (0x7c36#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa6)

private theorem agrees_a7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa7 := by
  sail_decode16 (0x7cd6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa7)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa8 := by
  sail_decode16 (0x7d76#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa8)

private theorem agrees_a9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xa9 := by
  sail_decode16 (0x6d9a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xa9)

private theorem agrees_aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xaa := by
  sail_decode16 (0x6159#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xaa)

private theorem agrees_ab (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s 0xab := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions[idx]!) 0xab)

def secp256k1pointdoubleDecodeStarts2 : List Nat := [0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab]

theorem secp256k1pointdoubleDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1pointdoubleDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_96 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_97 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_98 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_99 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_9f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_a9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_aa s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s) (agrees_ab s profile) (
      (by simp)))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
