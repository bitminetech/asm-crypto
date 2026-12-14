import Models.RISCV64SailDecodeAES
import Models.BlsFp12CyclotomicSquareStandardImage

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

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xc6 := by
  sail_decode32 (0x20813a03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xc6)

private theorem agrees_c7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xc7 := by
  sail_decode32 (0x21013a83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xc7)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xc8 := by
  sail_decode32 (0x21813b03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xc8)

private theorem agrees_c9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xc9 := by
  sail_decode32 (0x22013b83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xc9)

private theorem agrees_ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xca := by
  sail_decode32 (0x22813c03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xca)

private theorem agrees_cb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xcb := by
  sail_decode32 (0x23013c83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xcb)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xcc := by
  sail_decode32 (0x23813d03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xcc)

private theorem agrees_cd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xcd := by
  sail_decode32 (0x24013d83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xcd)

private theorem agrees_ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xce := by
  sail_decode32 (0x25010113#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xce)

private theorem agrees_cf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s 0xcf := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions[idx]!) 0xcf)

def blsfp12cyclotomicsquarestandardDecodeStarts11 : List Nat := [0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf]

theorem blsfp12cyclotomicsquarestandardDecodePart11 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12cyclotomicsquarestandardDecodeStarts11) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_c6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_c7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_c8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_c9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_ca s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_cb s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_cc s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_cd s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_ce s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s) (agrees_cf s profile) (
      (by simp)))))))))))) off h

end Crypto.RISCV64.SailPort
