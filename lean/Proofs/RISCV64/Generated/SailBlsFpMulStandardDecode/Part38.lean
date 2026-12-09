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

private theorem agrees_2f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2f8 := by
  sail_decode32 (0x414787b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2f8)

private theorem agrees_2f9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2f9 := by
  sail_decode32 (0x18b6a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2f9)

private theorem agrees_2fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2fa := by
  sail_decode32 (0x18bba83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2fa)

private theorem agrees_2fb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2fb := by
  sail_decode32 (0x15e3b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2fb)

private theorem agrees_2fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2fc := by
  sail_decode32 (0x415e0833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2fc)

private theorem agrees_2fd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2fd := by
  sail_decode32 (0x1483c33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2fd)

private theorem agrees_2fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2fe := by
  sail_decode32 (0x41480833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2fe)

private theorem agrees_2ff (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x2ff := by
  sail_decode32 (0x18b6a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x2ff)

private theorem agrees_300 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x300 := by
  sail_decode32 (0x20bba83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x300)

private theorem agrees_301 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x301 := by
  sail_decode32 (0x15ebb33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x301)

private theorem agrees_302 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x302 := by
  sail_decode32 (0x415e88b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x302)

private theorem agrees_303 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x303 := by
  sail_decode32 (0x148bc33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x303)

private theorem agrees_304 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x304 := by
  sail_decode32 (0x414888b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x304)

private theorem agrees_305 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x305 := by
  sail_decode32 (0x18b6a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x305)

private theorem agrees_306 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x306 := by
  sail_decode32 (0x28bba83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x306)

private theorem agrees_307 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x307 := by
  sail_decode32 (0x15f3b33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x307)

private theorem agrees_308 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x308 := by
  sail_decode32 (0x415f0433#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x308)

private theorem agrees_309 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x309 := by
  sail_decode32 (0x1443c33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x309)

private theorem agrees_30a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30a := by
  sail_decode32 (0x41440433#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30a)

private theorem agrees_30b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s 0x30b := by
  sail_decode32 (0x18b6a33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions[idx]!) 0x30b)

def blsfpmulstandardDecodeStarts38 : List Nat := [0x2f8, 0x2f9, 0x2fa, 0x2fb, 0x2fc, 0x2fd, 0x2fe, 0x2ff, 0x300, 0x301, 0x302, 0x303, 0x304, 0x305, 0x306, 0x307, 0x308, 0x309, 0x30a, 0x30b]

theorem blsfpmulstandardDecodePart38 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpmulstandardDecodeStarts38) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2f8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2f9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2fa s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2fb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2fc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2fd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2fe s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_2ff s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_300 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_301 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_302 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_303 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_304 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_305 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_306 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_307 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_308 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_309 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpMul.Standard.riscvInstructions) s) (agrees_30b s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
