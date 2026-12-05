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

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x58 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x59 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5a := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5b := by
  sail_decode32 (0x900ff0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5c := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5d := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5e := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x5f := by
  sail_decode32 (0x8f6ff0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x60 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x61 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x62 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x63 := by
  sail_decode32 (0x8ecff0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x64 := by
  sail_decode32 (0x49d293#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x65 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x66 := by
  sail_decode16 (0x92ca#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x67 := by
  sail_decode32 (0x2b283#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x68 := by
  sail_decode32 (0x299313#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x69 := by
  sail_decode32 (0x62d2b3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x6a := by
  sail_decode32 (0xf2fa93#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x6b := by
  sail_decode32 (0xa8e63#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x6b)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x6c := by
  sail_decode32 (0x3000293#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x6d := by
  sail_decode32 (0x25a82b3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x6d)

def blsfppowDecodeStarts4 : List Nat := [0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d]

theorem blsfppowDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowDecodeStarts4) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_6b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_6d s profile) (
      (by simp)))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
