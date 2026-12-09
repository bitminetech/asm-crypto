import Models.BlsFpMulStandardImage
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

private theorem agrees_2bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2bc := by
  sail_decode16 (0x93d2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2bc)

private theorem agrees_2bd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2bd := by
  sail_decode32 (0x143ba33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2bd)

private theorem agrees_2be (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2be := by
  sail_decode16 (0x93da#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2be)

private theorem agrees_2bf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2bf := by
  sail_decode32 (0x163bb33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2bf)

private theorem agrees_2c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c0 := by
  sail_decode16 (0x9b52#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c0)

private theorem agrees_2c1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c1 := by
  sail_decode16 (0x9b56#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c1)

private theorem agrees_2c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c2 := by
  sail_decode32 (0x18bba03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c2)

private theorem agrees_2c3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c3 := by
  sail_decode32 (0x349bab3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c3)

private theorem agrees_2c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c4 := by
  sail_decode32 (0x3498a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c4)

private theorem agrees_2c5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c5 := by
  sail_decode16 (0x9e52#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c5)

private theorem agrees_2c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c6 := by
  sail_decode32 (0x14e3a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c6)

private theorem agrees_2c7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c7 := by
  sail_decode16 (0x9e5a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c7)

private theorem agrees_2c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c8 := by
  sail_decode32 (0x16e3b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c8)

private theorem agrees_2c9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2c9 := by
  sail_decode16 (0x9b52#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2c9)

private theorem agrees_2ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2ca := by
  sail_decode16 (0x9b56#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2ca)

private theorem agrees_2cb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2cb := by
  sail_decode32 (0x20bba03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2cb)

private theorem agrees_2cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2cc := by
  sail_decode32 (0x349bab3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2cc)

private theorem agrees_2cd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2cd := by
  sail_decode32 (0x3498a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2cd)

private theorem agrees_2ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2ce := by
  sail_decode16 (0x9ed2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2ce)

private theorem agrees_2cf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2cf := by
  sail_decode32 (0x14eba33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2cf)

def blsfpmulstandardDecodeStarts35 : List Nat := [0x2bc, 0x2bd, 0x2be, 0x2bf, 0x2c0, 0x2c1, 0x2c2, 0x2c3, 0x2c4, 0x2c5, 0x2c6, 0x2c7, 0x2c8, 0x2c9, 0x2ca, 0x2cb, 0x2cc, 0x2cd, 0x2ce, 0x2cf]

theorem blsfpmulstandardDecodePart35 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpmulstandardDecodeStarts35) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2bc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2bd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2be s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2bf s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2c9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2ca s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2cb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2cc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2cd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2ce s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2cf s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
