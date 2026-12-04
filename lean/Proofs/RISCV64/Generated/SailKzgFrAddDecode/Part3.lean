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

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x24 := by
  sail_decode32 (0x1ee6eb3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x25 := by
  sail_decode32 (0x85b303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x26 := by
  sail_decode32 (0x673e33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x27 := by
  sail_decode32 (0x40670f33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x28 := by
  sail_decode32 (0x1df3f33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x29 := by
  sail_decode32 (0x1ee6eb3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2a := by
  sail_decode32 (0x105b303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2b := by
  sail_decode32 (0x67be33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2c := by
  sail_decode32 (0x40678f33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2d := by
  sail_decode32 (0x1df3f33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2e := by
  sail_decode32 (0x1ee6eb3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s 0x2f := by
  sail_decode32 (0x185b303#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions[idx]!) 0x2f)

def kzgfraddDecodeStarts3 : List Nat := [0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f]

theorem kzgfraddDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfraddDecodeStarts3) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s) (agrees_2f s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort
