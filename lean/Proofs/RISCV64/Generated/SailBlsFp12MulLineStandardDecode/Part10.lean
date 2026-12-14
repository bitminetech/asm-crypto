import Models.RISCV64SailDecodeAES
import Models.BlsFp12MulLineStandardImage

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

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0xb4 := by
  sail_decode32 (0x24013d83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0xb4)

private theorem agrees_b5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0xb5 := by
  sail_decode32 (0x25010113#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0xb5)

private theorem agrees_b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0xb6 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0xb6)

def blsfp12mullinestandardDecodeStarts10 : List Nat := [0xb4, 0xb5, 0xb6]

theorem blsfp12mullinestandardDecodePart10 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12mullinestandardDecodeStarts10) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_b4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_b5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_b6 s profile) (
      (by simp))))) off h

end Crypto.RISCV64.SailPort
