import Models.KzgRecoverCellsAndKzgProofsImage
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

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x140 := by
  sail_decode16 (0x4d81#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x140)

private theorem agrees_141 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x141 := by
  sail_decode32 (0x5d9313#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x141)

private theorem agrees_142 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x142 := by
  sail_decode32 (0x6d0533#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x142)

private theorem agrees_143 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x143 := by
  sail_decode32 (0x6c85b3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x143)

private theorem agrees_144 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x144 := by
  sail_decode32 (0x1822b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x144)

private theorem agrees_145 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x145 := by
  sail_decode32 (0x44028293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x145)

private theorem agrees_146 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x146 := by
  sail_decode32 (0x5a0633#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x146)

private theorem agrees_147 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x147 := by
  sail_decode32 (0xd2cf90ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x147)

private theorem agrees_148 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x148 := by
  sail_decode32 (0x5d9313#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x148)

private theorem agrees_149 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x149 := by
  sail_decode16 (0x936a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x149)

private theorem agrees_14a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14a := by
  sail_decode32 (0x1823b7#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14a)

private theorem agrees_14b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14b := by
  sail_decode32 (0x44038393#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14b)

private theorem agrees_14c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14c := by
  sail_decode16 (0x93d2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14c)

private theorem agrees_14d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14d := by
  sail_decode16 (0x8e9e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14d)

private theorem agrees_14e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14e := by
  sail_decode16 (0x8f1a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14e)

private theorem agrees_14f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x14f := by
  sail_decode16 (0x4391#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x14f)

private theorem agrees_150 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x150 := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x150)

private theorem agrees_151 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x151 := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x151)

private theorem agrees_152 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x152 := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x152)

private theorem agrees_153 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s 0x153 := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions[idx]!) 0x153)

def kzgrecovercellsandkzgproofsDecodeStarts16 : List Nat := [0x140, 0x141, 0x142, 0x143, 0x144, 0x145, 0x146, 0x147, 0x148, 0x149, 0x14a, 0x14b, 0x14c, 0x14d, 0x14e, 0x14f, 0x150, 0x151, 0x152, 0x153]

theorem kzgrecovercellsandkzgproofsDecodePart16 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgrecovercellsandkzgproofsDecodeStarts16) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_140 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_141 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_142 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_143 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_144 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_145 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_146 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_147 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_148 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_149 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_14f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_150 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_151 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_152 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s) (agrees_153 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
