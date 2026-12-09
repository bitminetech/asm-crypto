import Models.BlsFpFromBytesStandardImage
import Models.RISCV64SailDecodePoly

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

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc8 := by
  sail_decode16 (0x7bc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc8)

private theorem agrees_c9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc9 := by
  sail_decode16 (0x7c66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc9)

private theorem agrees_ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xca := by
  sail_decode16 (0x6c8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xca)

private theorem agrees_cb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xcb := by
  sail_decode16 (0x6d2a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xcb)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xcc := by
  sail_decode16 (0x6dca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xcc)

private theorem agrees_cd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xcd := by
  sail_decode16 (0x610d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xcd)

private theorem agrees_ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xce := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xce)

private theorem agrees_cf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xcf := by
  sail_decode16 (0x4529#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xcf)

private theorem agrees_d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd0 := by
  sail_decode16 (0x70c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd0)

private theorem agrees_d1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd1 := by
  sail_decode16 (0x7462#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd1)

private theorem agrees_d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd2 := by
  sail_decode16 (0x6486#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd2)

private theorem agrees_d3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd3 := by
  sail_decode16 (0x6926#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd3)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd4 := by
  sail_decode16 (0x69c6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd4)

private theorem agrees_d5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd5 := by
  sail_decode16 (0x6a66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd5)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd6 := by
  sail_decode16 (0x7a86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd6)

private theorem agrees_d7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd7 := by
  sail_decode16 (0x7b26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd7)

private theorem agrees_d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd8 := by
  sail_decode16 (0x7bc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd8)

private theorem agrees_d9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xd9 := by
  sail_decode16 (0x7c66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xd9)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xda := by
  sail_decode16 (0x6c8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xda)

private theorem agrees_db (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xdb := by
  sail_decode16 (0x6d2a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xdb)

def blsfpfrombytesstandardDecodeStarts10 : List Nat := [0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf, 0xd0, 0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xdb]

theorem blsfpfrombytesstandardDecodePart10 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpfrombytesstandardDecodeStarts10) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_ca s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_cb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_cc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_cd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_ce s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_cf s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_d9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_da s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_db s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
