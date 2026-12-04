import Models.KzgFrMulImage
import Models.RISCV64SailDecodeAES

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

private theorem agrees_114 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x114 := by
  sail_decode16 (0x92da#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x114)

private theorem agrees_115 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x115 := by
  sail_decode32 (0x162bb33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x115)

private theorem agrees_116 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x116 := by
  sail_decode16 (0x9b52#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x116)

private theorem agrees_117 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x117 := by
  sail_decode16 (0x9b56#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x117)

private theorem agrees_118 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x118 := by
  sail_decode32 (0x3f70a33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x118)

private theorem agrees_119 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x119 := by
  sail_decode32 (0x3f73ab3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x119)

private theorem agrees_11a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11a := by
  sail_decode16 (0x9352#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11a)

private theorem agrees_11b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11b := by
  sail_decode32 (0x1433a33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11b)

private theorem agrees_11c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11c := by
  sail_decode16 (0x935a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11c)

private theorem agrees_11d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11d := by
  sail_decode32 (0x1633b33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11d)

private theorem agrees_11e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11e := by
  sail_decode16 (0x9b52#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11e)

private theorem agrees_11f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x11f := by
  sail_decode16 (0x9b56#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x11f)

def kzgfrmulDecodeStarts23 : List Nat := [0x114, 0x115, 0x116, 0x117, 0x118, 0x119, 0x11a, 0x11b, 0x11c, 0x11d, 0x11e, 0x11f]

theorem kzgfrmulDecodePart23 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrmulDecodeStarts23) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_114 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_115 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_116 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_117 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_118 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_119 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_11f s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort
