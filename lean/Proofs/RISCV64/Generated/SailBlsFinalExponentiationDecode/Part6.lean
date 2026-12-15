import Models.RISCV64SailDecodeAES
import Models.BlsFinalExponentiationImage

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

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6c := by
  sail_decode16 (0x6b86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6d := by
  sail_decode16 (0x6c26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6e := by
  sail_decode16 (0x6cc6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6f := by
  sail_decode16 (0x6d66#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x70 := by
  sail_decode16 (0x7d86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x71 := by
  sail_decode16 (0x6165#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x72 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x72)

def blsfinalexponentiationDecodeStarts6 : List Nat := [0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72]

theorem blsfinalexponentiationDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfinalexponentiationDecodeStarts6) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_72 s profile) (
      (by simp))))))))) off h

end Crypto.RISCV64.SailPort
