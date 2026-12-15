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

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5a := by
  sail_decode32 (0x6c098593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5b := by
  sail_decode32 (0x98aff0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5c := by
  sail_decode16 (0x854e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5d := by
  sail_decode32 (0x6c098593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5e := by
  sail_decode32 (0x48098613#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x5f := by
  sail_decode32 (0x87cff0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x60 := by
  sail_decode32 (0x48098513#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x61 := by
  sail_decode32 (0x24098593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x62 := by
  sail_decode16 (0x8626#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x63 := by
  sail_decode32 (0x86eff0ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x64 := by
  sail_decode16 (0x6082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x65 := by
  sail_decode16 (0x6422#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x66 := by
  sail_decode16 (0x64c2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x67 := by
  sail_decode16 (0x6962#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x68 := by
  sail_decode16 (0x7982#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x69 := by
  sail_decode16 (0x7a22#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6a := by
  sail_decode16 (0x7ac2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s 0x6b := by
  sail_decode16 (0x7b62#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions[idx]!) 0x6b)

def blsfinalexponentiationDecodeStarts5 : List Nat := [0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b]

theorem blsfinalexponentiationDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfinalexponentiationDecodeStarts5) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s) (agrees_6b s profile) (
      (by simp)))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
