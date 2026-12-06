import Models.RISCV64SailDecodeAES
import Models.AES128GCMADImage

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

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc0 := by
  sail_decode32 (0x37813c03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc0)

private theorem agrees_c1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc1 := by
  sail_decode32 (0x38013c83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc1)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc2 := by
  sail_decode32 (0x38813d03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc2)

private theorem agrees_c3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc3 := by
  sail_decode32 (0x39013d83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc3)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc4 := by
  sail_decode32 (0x3a010113#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc4)

private theorem agrees_c5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s 0xc5 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[idx]!) 0xc5)

def aes128gcmadDecodeStarts8 : List Nat := [0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5]

theorem aes128gcmadDecodePart8 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ aes128gcmadDecodeStarts8) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s) (agrees_c5 s profile) (
      (by simp)))))))) off h

end Crypto.RISCV64.SailPort
