import Proofs.BlsFpPow.RISCVCode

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

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x84 := by
  sail_decode32 (0x36013a83#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x84)

private theorem agrees_85 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x85 := by
  sail_decode32 (0x36813b03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x85)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x86 := by
  sail_decode32 (0x37013b83#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x86)

private theorem agrees_87 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x87 := by
  sail_decode32 (0x37813c03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x87)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x88 := by
  sail_decode32 (0x38013c83#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x88)

private theorem agrees_89 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x89 := by
  sail_decode32 (0x38813d03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x89)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x8a := by
  sail_decode32 (0x39013d83#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x8a)

private theorem agrees_8b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x8b := by
  sail_decode32 (0x3a010113#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x8b)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x8c := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x8c)

def blsfppowDecodeStarts6 : List Nat := [0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c]

theorem blsfppowDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowDecodeStarts6) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_84 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_85 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_86 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_87 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_88 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_89 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_8a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_8b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_8c s profile) (
      (by simp))))))))))) off h

end Crypto.RISCV64.SailPort
