import Models.KzgFrAddImage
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

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x3c := by
  sail_decode32 (0x1d6bf33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x3d := by
  sail_decode32 (0x41d686b3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x3e := by
  sail_decode32 (0x1ee6eb3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x3f := by
  sail_decode32 (0x85b303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x3f)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x40 := by
  sail_decode32 (0x737333#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x41 := by
  sail_decode32 (0x673e33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x42 := by
  sail_decode32 (0x40670733#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x43 := by
  sail_decode32 (0x1d73f33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x44 := by
  sail_decode32 (0x41d70733#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x45 := by
  sail_decode32 (0x1ee6eb3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x46 := by
  sail_decode32 (0x105b303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x47 := by
  sail_decode32 (0x737333#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x47)

def kzgfraddDecodeStarts5 : List Nat := [0x3c, 0x3d, 0x3e, 0x3f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]

theorem kzgfraddDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfraddDecodeStarts5) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_3f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_47 s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort
