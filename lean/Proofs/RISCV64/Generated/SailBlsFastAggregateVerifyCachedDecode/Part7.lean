import Models.BlsFastAggregateVerifyCachedImage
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

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x8c := by
  sail_decode32 (0x28963#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x8c)

private theorem agrees_8d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x8d := by
  sail_decode16 (0x850a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x8d)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x8e := by
  sail_decode16 (0x85d2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x8e)

private theorem agrees_8f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x8f := by
  sail_decode16 (0x8656#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x8f)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x90 := by
  sail_decode16 (0x86da#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x90)

private theorem agrees_91 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x91 := by
  sail_decode16 (0x875e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x91)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x92 := by
  sail_decode32 (0xd59ff0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x92)

private theorem agrees_93 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x93 := by
  sail_decode16 (0x4501#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x93)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x94 := by
  sail_decode16 (0x7092#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x94)

private theorem agrees_95 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x95 := by
  sail_decode16 (0x7432#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x95)

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x96 := by
  sail_decode16 (0x74d2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x96)

private theorem agrees_97 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x97 := by
  sail_decode16 (0x7972#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x97)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x98 := by
  sail_decode16 (0x6996#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x98)

private theorem agrees_99 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x99 := by
  sail_decode16 (0x6a36#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x99)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9a := by
  sail_decode16 (0x6ad6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9a)

private theorem agrees_9b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9b := by
  sail_decode16 (0x6b76#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9b)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9c := by
  sail_decode16 (0x7b96#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9c)

private theorem agrees_9d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9d := by
  sail_decode16 (0x7c36#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9d)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9e := by
  sail_decode16 (0x7cd6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9e)

private theorem agrees_9f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0x9f := by
  sail_decode16 (0x7d76#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0x9f)

def blsfastaggregateverifycachedDecodeStarts7 : List Nat := [0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f]

theorem blsfastaggregateverifycachedDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfastaggregateverifycachedDecodeStarts7) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_8c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_8d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_8e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_8f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_90 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_91 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_92 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_93 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_94 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_95 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_96 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_97 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_98 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_99 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_9f s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
