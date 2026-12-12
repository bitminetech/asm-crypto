import Models.RISCV64SailDecodeAES
import Models.BlsKeyValidateImage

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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x0 := by
  sail_decode16 (0x7111#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x1 := by
  sail_decode16 (0xe906#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x2 := by
  sail_decode16 (0xed22#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x3 := by
  sail_decode16 (0xf126#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x4 := by
  sail_decode16 (0xf54a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x5 := by
  sail_decode16 (0xf94e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x6 := by
  sail_decode16 (0xfd52#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x7 := by
  sail_decode16 (0xe1d6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x8 := by
  sail_decode16 (0xe5da#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x9 := by
  sail_decode16 (0xe9de#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xa := by
  sail_decode16 (0xede2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xb := by
  sail_decode16 (0xf1e6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xc := by
  sail_decode16 (0xf5ea#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xd := by
  sail_decode16 (0xf9ee#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xe := by
  sail_decode16 (0x892e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0xf := by
  sail_decode16 (0x858a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x10 := by
  sail_decode32 (0xf31ff0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x11 := by
  sail_decode16 (0x82aa#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x12 := by
  sail_decode32 (0x12b293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s 0x13 := by
  sail_decode32 (0x593023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions[idx]!) 0x13)

def blskeyvalidateDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x12, 0x13]

theorem blskeyvalidateDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blskeyvalidateDecodeStarts0) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s) (agrees_13 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
