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

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa0 := by
  sail_decode32 (0x5d3423#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa0)

private theorem agrees_a1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa1 := by
  sail_decode32 (0x18d3823#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa1)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa2 := by
  sail_decode16 (0x62a2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa2)

private theorem agrees_a3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa3 := by
  sail_decode32 (0x5d3c23#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa3)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa4 := by
  sail_decode32 (0x33d3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa4)

private theorem agrees_a5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa5 := by
  sail_decode32 (0x34d3423#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa5)

private theorem agrees_a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa6 := by
  sail_decode32 (0x35d3823#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa6)

private theorem agrees_a7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa7 := by
  sail_decode16 (0x856a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa7)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa8 := by
  sail_decode16 (0x65a6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa8)

private theorem agrees_a9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xa9 := by
  sail_decode32 (0x402b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xa9)

private theorem agrees_aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xaa := by
  sail_decode32 (0x5b0633#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xaa)

private theorem agrees_ab (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xab := by
  sail_decode32 (0x53283#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xab)

private theorem agrees_ac (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xac := by
  sail_decode32 (0x1053303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xac)

private theorem agrees_ad (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xad := by
  sail_decode32 (0x3000393#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xad)

private theorem agrees_ae (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xae := by
  sail_decode32 (0x27282b3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xae)

private theorem agrees_af (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xaf := by
  sail_decode16 (0x6385#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xaf)

private theorem agrees_b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xb0 := by
  sail_decode32 (0x84038393#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xb0)

private theorem agrees_b1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xb1 := by
  sail_decode32 (0x2730333#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xb1)

private theorem agrees_b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xb2 := by
  sail_decode16 (0x929a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xb2)

private theorem agrees_b3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s 0xb3 := by
  sail_decode32 (0x7028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions[idx]!) 0xb3)

def kzgverifycellkzgproofbatchDecodeStarts8 : List Nat := [0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0, 0xb1, 0xb2, 0xb3]

theorem kzgverifycellkzgproofbatchDecodePart8 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgverifycellkzgproofbatchDecodeStarts8) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_a9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_aa s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_ab s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_ac s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_ad s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_ae s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_af s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_b0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_b1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_b2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s) (agrees_b3 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
