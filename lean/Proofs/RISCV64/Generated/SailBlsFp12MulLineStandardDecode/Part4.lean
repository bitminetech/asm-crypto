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

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x48 := by
  sail_decode16 (0x120c#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x49 := by
  sail_decode32 (0x657070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x49)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4a := by
  sail_decode16 (0x308#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4a)

private theorem agrees_4b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4b := by
  sail_decode16 (0x120c#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4c := by
  sail_decode16 (0x8626#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4d := by
  sail_decode32 (0x5cd070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4e := by
  sail_decode32 (0xc090513#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x4f := by
  sail_decode16 (0x85d2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x50 := by
  sail_decode16 (0x190#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x51 := by
  sail_decode32 (0x941fc0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x52 := by
  sail_decode16 (0x188#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x53 := by
  sail_decode16 (0x108c#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x54 := by
  sail_decode16 (0x1210#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x55 := by
  sail_decode32 (0x5b7070ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x56 := by
  sail_decode16 (0x854e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x57 := by
  sail_decode32 (0xc0a0593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x58 := by
  sail_decode16 (0x310#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s 0x59 := by
  sail_decode32 (0x92bfc0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions[idx]!) 0x59)

def blsfp12mullinestandardDecodeStarts4 : List Nat := [0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59]

theorem blsfp12mullinestandardDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12mullinestandardDecodeStarts4) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_49 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s) (agrees_59 s profile) (
      (by simp)))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
