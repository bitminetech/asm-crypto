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

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x50 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x51 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x52 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x53 := by
  sail_decode32 (0x809c063#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x54 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x55 := by
  sail_decode16 (0x85aa#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x56 := by
  sail_decode16 (0x1810#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x57 := by
  sail_decode32 (0xe7bfe0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x58 := by
  sail_decode16 (0x1808#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x59 := by
  sail_decode16 (0x85aa#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5a := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5b := by
  sail_decode32 (0xe71fe0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5c := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5d := by
  sail_decode16 (0x85aa#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5e := by
  sail_decode16 (0x1810#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x5f := by
  sail_decode32 (0xe67fe0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x60 := by
  sail_decode16 (0x1808#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x61 := by
  sail_decode16 (0x85aa#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x62 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s 0x63 := by
  sail_decode32 (0xe5dfe0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions[idx]!) 0x63)

def blsfppowstandardDecodeStarts4 : List Nat := [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63]

theorem blsfppowstandardDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowstandardDecodeStarts4) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s) (agrees_63 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
