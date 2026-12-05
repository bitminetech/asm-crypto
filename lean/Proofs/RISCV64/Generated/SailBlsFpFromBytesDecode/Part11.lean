import Models.RISCV64SailDecodePoly
import Models.BlsFpFromBytesImage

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

private theorem agrees_d1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd1 := by
  sail_decode16 (0x7462#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd1)

private theorem agrees_d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd2 := by
  sail_decode16 (0x6486#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd2)

private theorem agrees_d3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd3 := by
  sail_decode16 (0x6926#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd3)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd4 := by
  sail_decode16 (0x69c6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd4)

private theorem agrees_d5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd5 := by
  sail_decode16 (0x6a66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd5)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd6 := by
  sail_decode16 (0x7a86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd6)

private theorem agrees_d7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd7 := by
  sail_decode16 (0x7b26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd7)

private theorem agrees_d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd8 := by
  sail_decode16 (0x7bc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd8)

private theorem agrees_d9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xd9 := by
  sail_decode16 (0x7c66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xd9)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xda := by
  sail_decode16 (0x6c8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xda)

private theorem agrees_db (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xdb := by
  sail_decode16 (0x6d2a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xdb)

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xdc := by
  sail_decode16 (0x6dca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xdc)

private theorem agrees_dd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xdd := by
  sail_decode16 (0x610d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xdd)

private theorem agrees_de (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s 0xde := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions[idx]!) 0xde)

def blsfpfrombytesDecodeStarts11 : List Nat := [0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde]

theorem blsfpfrombytesDecodePart11 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpfrombytesDecodeStarts11) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_d9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_da s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_db s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_dc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_dd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s) (agrees_de s profile) (
      (by simp)))))))))))))))) off h

end Crypto.RISCV64.SailPort
