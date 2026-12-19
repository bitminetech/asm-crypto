import Models.BlsCoreVerifyPointImage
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

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x50 := by
  sail_decode16 (0x79c2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x51 := by
  sail_decode16 (0x7a62#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x52 := by
  sail_decode16 (0x6a86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x53 := by
  sail_decode16 (0x6b26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x54 := by
  sail_decode16 (0x6bc6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x55 := by
  sail_decode16 (0x6c66#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x56 := by
  sail_decode16 (0x7c86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x57 := by
  sail_decode16 (0x7d26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x58 := by
  sail_decode16 (0x7dc6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x59 := by
  sail_decode16 (0x6109#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s 0x5a := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions[idx]!) 0x5a)

def blscoreverifypointDecodeStarts4 : List Nat := [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a]

theorem blscoreverifypointDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blscoreverifypointDecodeStarts4) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s) (agrees_5a s profile) (
      (by simp))))))))))))) off h

end Crypto.RISCV64.SailPort
