import Models.BlsFpPowStandardImage
import Proofs.BlsFpPow.RISCVStandardCode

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

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x78 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x79 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7a := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7b := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7c := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7c)

private theorem agrees_7d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7d := by
  sail_decode32 (0xf809d4e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7d)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7e := by
  sail_decode16 (0x8e8a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7e)

private theorem agrees_7f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x7f := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x7f)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x80 := by
  sail_decode16 (0x4399#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x80)

private theorem agrees_81 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x81 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x81)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x82 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x82)

private theorem agrees_83 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x83 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x83)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x84 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x84)

private theorem agrees_85 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x85 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x85)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x86 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x86)

private theorem agrees_87 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x87 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x87)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x88 := by
  sail_decode32 (0x33013083#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x88)

private theorem agrees_89 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x89 := by
  sail_decode32 (0x33813403#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x89)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x8a := by
  sail_decode32 (0x34013483#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x8a)

private theorem agrees_8b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x8b := by
  sail_decode32 (0x34813903#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x8b)

def blsfppowstandardDecodeStarts6 : List Nat := [0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b]

theorem blsfppowstandardDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowstandardDecodeStarts6) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_7f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_80 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_81 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_82 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_83 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_84 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_85 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_86 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_87 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_88 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_89 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_8a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_8b s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
