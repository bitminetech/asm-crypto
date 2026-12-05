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

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x42 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x43 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x44 := by
  sail_decode16 (0xa849#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x45 := by
  sail_decode32 (0x3000293#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x46 := by
  sail_decode32 (0x25a82b3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x47 := by
  sail_decode32 (0x510a33#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x47)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x48 := by
  sail_decode32 (0x30a0a13#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x49 := by
  sail_decode16 (0x8ed2#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x49)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4a := by
  sail_decode16 (0x8f0a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4a)

private theorem agrees_4b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4b := by
  sail_decode16 (0x4399#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4c := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4d := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4e := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x4f := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x50 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x51 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x52 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x53 := by
  sail_decode32 (0x609c363#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x54 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x55 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x56 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x57 := by
  sail_decode32 (0x90aff0ef#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x57)

def blsfppowDecodeStarts3 : List Nat := [0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57]

theorem blsfppowDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowDecodeStarts3) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_47 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_49 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_57 s profile) (
      (by simp)))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
