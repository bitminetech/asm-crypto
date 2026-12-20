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

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0xa0 := by
  sail_decode16 (0x6d9a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0xa0)

private theorem agrees_a1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0xa1 := by
  sail_decode16 (0x6159#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0xa1)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0xa2 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0xa2)

private theorem agrees_a3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0xa3 := by
  sail_decode16 (0x4505#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0xa3)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s 0xa4 := by
  sail_decode16 (0xb7c5#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions[idx]!) 0xa4)

def blsfastaggregateverifycachedDecodeStarts8 : List Nat := [0xa0, 0xa1, 0xa2, 0xa3, 0xa4]

theorem blsfastaggregateverifycachedDecodePart8 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfastaggregateverifycachedDecodeStarts8) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_a0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_a1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_a2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_a3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s) (agrees_a4 s profile) (
      (by simp))))))) off h

end Crypto.RISCV64.SailPort
