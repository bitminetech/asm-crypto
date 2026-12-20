import Models.KzgVerifyBlobKzgProofBatchImage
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

private theorem agrees_154 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x154 := by
  sail_decode16 (0x8e96#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x154)

private theorem agrees_155 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x155 := by
  sail_decode32 (0x8c0f13#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x155)

private theorem agrees_156 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x156 := by
  sail_decode16 (0x43c9#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x156)

private theorem agrees_157 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x157 := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x157)

private theorem agrees_158 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x158 := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x158)

private theorem agrees_159 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x159 := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x159)

private theorem agrees_15a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15a := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15a)

private theorem agrees_15b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15b := by
  sail_decode16 (0x13fd#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15b)

private theorem agrees_15c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15c := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15c)

private theorem agrees_15d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15d := by
  sail_decode32 (0x98c0593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15d)

private theorem agrees_15e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15e := by
  sail_decode32 (0x1202b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15e)

private theorem agrees_15f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x15f := by
  sail_decode32 (0x12028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x15f)

private theorem agrees_160 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x160 := by
  sail_decode32 (0x548533#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x160)

private theorem agrees_161 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x161 := by
  sail_decode32 (0xd88f90ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x161)

private theorem agrees_162 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x162 := by
  sail_decode32 (0x802b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x162)

private theorem agrees_163 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x163 := by
  sail_decode32 (0x16028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x163)

private theorem agrees_164 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x164 := by
  sail_decode32 (0x5a8533#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x164)

private theorem agrees_165 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x165 := by
  sail_decode32 (0x802b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x165)

private theorem agrees_166 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x166 := by
  sail_decode32 (0xd028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x166)

private theorem agrees_167 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x167 := by
  sail_decode32 (0x5a85b3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x167)

def kzgverifyblobkzgproofbatchDecodeStarts17 : List Nat := [0x154, 0x155, 0x156, 0x157, 0x158, 0x159, 0x15a, 0x15b, 0x15c, 0x15d, 0x15e, 0x15f, 0x160, 0x161, 0x162, 0x163, 0x164, 0x165, 0x166, 0x167]

theorem kzgverifyblobkzgproofbatchDecodePart17 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgverifyblobkzgproofbatchDecodeStarts17) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_154 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_155 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_156 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_157 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_158 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_159 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_15f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_160 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_161 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_162 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_163 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_164 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_165 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_166 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_167 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
