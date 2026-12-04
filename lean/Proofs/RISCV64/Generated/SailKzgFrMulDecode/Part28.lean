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

private theorem agrees_150 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x150 := by
  sail_decode32 (0x18bba03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x150)

private theorem agrees_151 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x151 := by
  sail_decode32 (0x349bab3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x151)

private theorem agrees_152 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x152 := by
  sail_decode32 (0x3498a33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x152)

private theorem agrees_153 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x153 := by
  sail_decode16 (0x9e52#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x153)

private theorem agrees_154 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x154 := by
  sail_decode32 (0x14e3a33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x154)

private theorem agrees_155 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x155 := by
  sail_decode16 (0x9e5a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x155)

private theorem agrees_156 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x156 := by
  sail_decode32 (0x16e3b33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x156)

private theorem agrees_157 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x157 := by
  sail_decode16 (0x9b52#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x157)

private theorem agrees_158 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x158 := by
  sail_decode16 (0x9b56#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x158)

private theorem agrees_159 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x159 := by
  sail_decode16 (0x94da#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x159)

private theorem agrees_15a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x15a := by
  sail_decode32 (0x164ba33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x15a)

private theorem agrees_15b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s 0x15b := by
  sail_decode16 (0x9952#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions[idx]!) 0x15b)

def kzgfrmulDecodeStarts28 : List Nat := [0x150, 0x151, 0x152, 0x153, 0x154, 0x155, 0x156, 0x157, 0x158, 0x159, 0x15a, 0x15b]

theorem kzgfrmulDecodePart28 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrmulDecodeStarts28) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_150 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_151 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_152 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_153 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_154 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_155 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_156 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_157 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_158 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_159 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_15a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrMul.riscvInstructions) s) (agrees_15b s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort
