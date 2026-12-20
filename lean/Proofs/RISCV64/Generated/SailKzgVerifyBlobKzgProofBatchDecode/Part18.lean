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

private theorem agrees_168 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x168 := by
  sail_decode32 (0x1b8c0613#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x168)

private theorem agrees_169 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x169 := by
  sail_decode32 (0xce9f70ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x169)

private theorem agrees_16a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16a := by
  sail_decode32 (0x1297#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16a)

private theorem agrees_16b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16b := by
  sail_decode32 (0x40428293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16b)

private theorem agrees_16c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16c := by
  sail_decode16 (0x8e96#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16c)

private theorem agrees_16d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16d := by
  sail_decode32 (0x248c0f13#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16d)

private theorem agrees_16e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16e := by
  sail_decode16 (0x43e1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16e)

private theorem agrees_16f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x16f := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x16f)

private theorem agrees_170 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x170 := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x170)

private theorem agrees_171 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x171 := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x171)

private theorem agrees_172 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x172 := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x172)

private theorem agrees_173 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x173 := by
  sail_decode16 (0x13fd#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x173)

private theorem agrees_174 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x174 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x174)

private theorem agrees_175 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x175 := by
  sail_decode32 (0x1e97#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x175)

private theorem agrees_176 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x176 := by
  sail_decode32 (0x2bae8e93#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x176)

private theorem agrees_177 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x177 := by
  sail_decode32 (0x38e8e93#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x177)

private theorem agrees_178 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x178 := by
  sail_decode32 (0x308c0f13#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x178)

private theorem agrees_179 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x179 := by
  sail_decode16 (0x4399#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x179)

private theorem agrees_17a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x17a := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x17a)

private theorem agrees_17b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s 0x17b := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions[idx]!) 0x17b)

def kzgverifyblobkzgproofbatchDecodeStarts18 : List Nat := [0x168, 0x169, 0x16a, 0x16b, 0x16c, 0x16d, 0x16e, 0x16f, 0x170, 0x171, 0x172, 0x173, 0x174, 0x175, 0x176, 0x177, 0x178, 0x179, 0x17a, 0x17b]

theorem kzgverifyblobkzgproofbatchDecodePart18 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgverifyblobkzgproofbatchDecodeStarts18) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_168 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_169 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_16f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_170 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_171 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_172 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_173 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_174 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_175 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_176 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_177 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_178 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_179 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_17a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s) (agrees_17b s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
