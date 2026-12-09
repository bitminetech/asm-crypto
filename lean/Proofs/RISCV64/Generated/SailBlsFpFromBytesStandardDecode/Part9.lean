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

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb4 := by
  sail_decode32 (0x2028e63#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb4)

private theorem agrees_b5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb5 := by
  sail_decode16 (0xe032#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb5)

private theorem agrees_b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb6 := by
  sail_decode16 (0xe436#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb6)

private theorem agrees_b7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb7 := by
  sail_decode16 (0xe83a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb7)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb8 := by
  sail_decode16 (0xec3e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb8)

private theorem agrees_b9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xb9 := by
  sail_decode16 (0xf042#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xb9)

private theorem agrees_ba (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xba := by
  sail_decode16 (0xf446#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xba)

private theorem agrees_bb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xbb := by
  sail_decode16 (0x850a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xbb)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xbc := by
  sail_decode32 (0x68e8593#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xbc)

private theorem agrees_bd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xbd := by
  sail_decode16 (0x8626#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xbd)

private theorem agrees_be (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xbe := by
  sail_decode32 (0xb9cff0ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xbe)

private theorem agrees_bf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xbf := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xbf)

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc0 := by
  sail_decode16 (0x70c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc0)

private theorem agrees_c1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc1 := by
  sail_decode16 (0x7462#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc1)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc2 := by
  sail_decode16 (0x6486#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc2)

private theorem agrees_c3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc3 := by
  sail_decode16 (0x6926#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc3)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc4 := by
  sail_decode16 (0x69c6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc4)

private theorem agrees_c5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc5 := by
  sail_decode16 (0x6a66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc5)

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc6 := by
  sail_decode16 (0x7a86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc6)

private theorem agrees_c7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s 0xc7 := by
  sail_decode16 (0x7b26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions[idx]!) 0xc7)

def blsfpfrombytesstandardDecodeStarts9 : List Nat := [0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7]

theorem blsfpfrombytesstandardDecodePart9 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpfrombytesstandardDecodeStarts9) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_b9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_ba s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_bb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_bc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_bd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_be s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_bf s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s) (agrees_c7 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
