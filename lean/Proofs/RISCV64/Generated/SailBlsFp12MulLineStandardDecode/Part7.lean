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

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x7e := by
  sail_decode16 (0x1208#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x7e)

private theorem agrees_7f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x7f := by
  sail_decode16 (0x30c#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x7f)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x80 := by
  sail_decode32 (0x18048613#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x80)

private theorem agrees_81 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x81 := by
  sail_decode32 (0x539070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x81)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x82 := by
  sail_decode32 (0xc098513#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x82)

private theorem agrees_83 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x83 := by
  sail_decode32 (0x60a0593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x83)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x84 := by
  sail_decode16 (0x190#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x84)

private theorem agrees_85 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x85 := by
  sail_decode32 (0x8abfc0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x85)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x86 := by
  sail_decode16 (0x188#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x86)

private theorem agrees_87 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x87 := by
  sail_decode16 (0x120c#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x87)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x88 := by
  sail_decode32 (0x5a3070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x88)

private theorem agrees_89 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x89 := by
  sail_decode16 (0x1208#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x89)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8a := by
  sail_decode16 (0x858a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8a)

private theorem agrees_8b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8b := by
  sail_decode16 (0x310#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8b)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8c := by
  sail_decode32 (0x519070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8c)

private theorem agrees_8d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8d := by
  sail_decode32 (0xc090513#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8d)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8e := by
  sail_decode32 (0xc0a0593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8e)

private theorem agrees_8f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x8f := by
  sail_decode16 (0x190#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x8f)

def blsfp12mullinestandardDecodeStarts7 : List Nat := [0x7e, 0x7f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f]

theorem blsfp12mullinestandardDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12mullinestandardDecodeStarts7) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_7e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_7f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_80 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_81 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_82 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_83 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_84 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_85 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_86 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_87 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_88 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_89 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_8f s profile) (
      (by simp)))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
