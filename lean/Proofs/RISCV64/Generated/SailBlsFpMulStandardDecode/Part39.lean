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

private theorem agrees_30c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30c := by
  sail_decode32 (0x144bab3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30c)

private theorem agrees_30d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30d := by
  sail_decode16 (0x1afd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30d)

private theorem agrees_30e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30e := by
  sail_decode32 (0x56cb33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30e)

private theorem agrees_30f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30f := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30f)

private theorem agrees_310 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x310 := by
  sail_decode32 (0x162c2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x310)

private theorem agrees_311 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x311 := by
  sail_decode32 (0x674b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x311)

private theorem agrees_312 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x312 := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x312)

private theorem agrees_313 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x313 := by
  sail_decode32 (0x1634333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x313)

private theorem agrees_314 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x314 := by
  sail_decode32 (0x77cb33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x314)

private theorem agrees_315 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x315 := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x315)

private theorem agrees_316 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x316 := by
  sail_decode32 (0x163c3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x316)

private theorem agrees_317 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x317 := by
  sail_decode32 (0x1c84b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x317)

private theorem agrees_318 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x318 := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x318)

private theorem agrees_319 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x319 := by
  sail_decode32 (0x16e4e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x319)

private theorem agrees_31a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31a := by
  sail_decode32 (0x1d8cb33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31a)

private theorem agrees_31b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31b := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31b)

private theorem agrees_31c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31c := by
  sail_decode32 (0x16eceb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31c)

private theorem agrees_31d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31d := by
  sail_decode32 (0x1e44b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31d)

private theorem agrees_31e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31e := by
  sail_decode32 (0x15b7b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31e)

private theorem agrees_31f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x31f := by
  sail_decode32 (0x16f4f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x31f)

def blsfpmulstandardDecodeStarts39 : List Nat := [0x30c, 0x30d, 0x30e, 0x30f, 0x310, 0x311, 0x312, 0x313, 0x314, 0x315, 0x316, 0x317, 0x318, 0x319, 0x31a, 0x31b, 0x31c, 0x31d, 0x31e, 0x31f]

theorem blsfpmulstandardDecodePart39 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpmulstandardDecodeStarts39) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_310 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_311 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_312 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_313 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_314 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_315 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_316 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_317 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_318 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_319 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_31f s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
