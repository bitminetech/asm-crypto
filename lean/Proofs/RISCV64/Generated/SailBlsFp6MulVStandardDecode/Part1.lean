import Models.RISCV64SailDecodeAES
import Models.BlsFp6MulVStandardImage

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

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x18 := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x19 := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1a := by
  sail_decode16 (0x13fd#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1b := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1c := by
  sail_decode16 (0x8eca#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1d := by
  sail_decode32 (0x6048f13#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1e := by
  sail_decode16 (0x43b1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x1f := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x20 := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x21 := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x22 := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x23 := by
  sail_decode16 (0x13fd#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x24 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x25 := by
  sail_decode16 (0x8e8a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x26 := by
  sail_decode16 (0x8f26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x27 := by
  sail_decode16 (0x43b1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x28 := by
  sail_decode32 (0xebe03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x29 := by
  sail_decode32 (0x1cf3023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2a := by
  sail_decode16 (0xea1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2b := by
  sail_decode16 (0xf21#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2c := by
  sail_decode16 (0x13fd#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2d := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2e := by
  sail_decode16 (0x7086#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s 0x2f := by
  sail_decode16 (0x7426#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions[idx]!) 0x2f)

def blsfp6mulvstandardDecodeStarts1 : List Nat := [0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f]

theorem blsfp6mulvstandardDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp6mulvstandardDecodeStarts1) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s) (agrees_2f s profile) (
      (by simp)))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
