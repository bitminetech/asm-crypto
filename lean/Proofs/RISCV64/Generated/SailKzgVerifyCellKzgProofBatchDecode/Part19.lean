import Models.KzgVerifyCellKzgProofBatchImage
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

private theorem agrees_17c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x17c := by
  sail_decode16 (0xc85#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x17c)

private theorem agrees_17d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x17d := by
  sail_decode16 (0xbfd9#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x17d)

private theorem agrees_17e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x17e := by
  sail_decode32 (0x422b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x17e)

private theorem agrees_17f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x17f := by
  sail_decode32 (0xa3028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x17f)

private theorem agrees_180 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x180 := by
  sail_decode32 (0x5b0733#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x180)

private theorem agrees_181 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x181 := by
  sail_decode16 (0x6562#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x181)

private theorem agrees_182 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x182 := by
  sail_decode16 (0x6586#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x182)

private theorem agrees_183 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x183 := by
  sail_decode16 (0x890#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x183)

private theorem agrees_184 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x184 := by
  sail_decode16 (0x86ca#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x184)

private theorem agrees_185 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x185 := by
  sail_decode32 (0x146b023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x185)

private theorem agrees_186 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x186 := by
  sail_decode32 (0xee7fd0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x186)

private theorem agrees_187 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x187 := by
  sail_decode32 (0x422b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x187)

private theorem agrees_188 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x188 := by
  sail_decode32 (0xac028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x188)

private theorem agrees_189 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x189 := by
  sail_decode32 (0x5b0d33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x189)

private theorem agrees_18a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18a := by
  sail_decode16 (0x4289#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18a)

private theorem agrees_18b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18b := by
  sail_decode32 (0x5d3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18b)

private theorem agrees_18c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18c := by
  sail_decode32 (0x422b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18c)

private theorem agrees_18d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18d := by
  sail_decode32 (0x88028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18d)

private theorem agrees_18e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18e := by
  sail_decode16 (0x92da#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18e)

private theorem agrees_18f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0x18f := by
  sail_decode16 (0x8e96#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0x18f)

def kzgverifycellkzgproofbatchDecodeStarts19 : List Nat := [0x17c, 0x17d, 0x17e, 0x17f, 0x180, 0x181, 0x182, 0x183, 0x184, 0x185, 0x186, 0x187, 0x188, 0x189, 0x18a, 0x18b, 0x18c, 0x18d, 0x18e, 0x18f]

theorem kzgverifycellkzgproofbatchDecodePart19 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgverifycellkzgproofbatchDecodeStarts19) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_17c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_17d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_17e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_17f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_180 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_181 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_182 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_183 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_184 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_185 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_186 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_187 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_188 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_189 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_18f s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
