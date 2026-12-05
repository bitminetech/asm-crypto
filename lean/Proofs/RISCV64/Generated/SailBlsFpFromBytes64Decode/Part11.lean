import Models.BlsFpFromBytes64Image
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

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xdc := by
  sail_decode32 (0xcd4fc0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xdc)

private theorem agrees_dd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xdd := by
  sail_decode16 (0x60ca#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xdd)

private theorem agrees_de (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xde := by
  sail_decode16 (0x646a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xde)

private theorem agrees_df (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xdf := by
  sail_decode16 (0x748a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xdf)

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe0 := by
  sail_decode16 (0x792a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe0)

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe1 := by
  sail_decode16 (0x79ca#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe2 := by
  sail_decode16 (0x7a6a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe3 := by
  sail_decode16 (0x6a8e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe4 := by
  sail_decode16 (0x6b2e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe5 := by
  sail_decode16 (0x6bce#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe6 := by
  sail_decode16 (0x6c6e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe7 := by
  sail_decode16 (0x7c8e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe8 := by
  sail_decode16 (0x7d2e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xe9 := by
  sail_decode16 (0x7dce#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xea := by
  sail_decode16 (0x6111#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s 0xeb := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions[idx]!) 0xeb)

def blsfpfrombytes64DecodeStarts11 : List Nat := [0xdc, 0xdd, 0xde, 0xdf, 0xe0, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb]

theorem blsfpfrombytes64DecodePart11 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfpfrombytes64DecodeStarts11) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_dc s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_dd s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_de s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_df s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpFromBytes64.riscvInstructions) s) (agrees_eb s profile) (
      (by simp)))))))))))))))))) off h

end Crypto.RISCV64.SailPort
