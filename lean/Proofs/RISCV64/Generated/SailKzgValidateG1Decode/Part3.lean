import Models.KzgValidateG1SailDecode
import Models.KzgValidateG1Image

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

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x3c := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x3d := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x3e := by
  sail_decode32 (0xfe039ce3#32) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x3f := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x3f)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x40 := by
  sail_decode16 (0x6082#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x41 := by
  sail_decode16 (0x6422#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x42 := by
  sail_decode16 (0x64c2#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x43 := by
  sail_decode16 (0x6962#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x44 := by
  sail_decode16 (0x7982#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x45 := by
  sail_decode16 (0x7a22#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x46 := by
  sail_decode16 (0x7ac2#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x47 := by
  sail_decode16 (0x7b62#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x47)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x48 := by
  sail_decode16 (0x6b86#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x49 := by
  sail_decode16 (0x6c26#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x49)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4a := by
  sail_decode16 (0x6cc6#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4a)

private theorem agrees_4b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4b := by
  sail_decode16 (0x6d66#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4c := by
  sail_decode16 (0x7d86#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4d := by
  sail_decode16 (0x6165#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4e := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s 0x4f := by
  sail_decode16 (0x8526#16) in s under profile as Crypto.KzgValidateG1.RISCV64.sailOperation
    agrees ((fun idx => Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions[idx]!) 0x4f)

def kzgvalidateg1DecodeStarts3 : List Nat := [0x3c, 0x3d, 0x3e, 0x3f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f]

theorem kzgvalidateg1DecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgvalidateg1DecodeStarts3) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_3f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_47 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_49 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s) (agrees_4f s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
