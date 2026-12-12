import Proofs.KzgRootsOfUnity.Qualified.RISCVCode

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

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x30 := by
  sail_decode32 (0xd57ff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x31 := by
  sail_decode16 (0x8526#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x32 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x33 := by
  sail_decode16 (0x1010#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x34 := by
  sail_decode32 (0x86dff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x35 := by
  sail_decode32 (0x4e97#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x36 := by
  sail_decode32 (0xcc0e8e93#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x37 := by
  sail_decode32 (0x28e8e93#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x38 := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x39 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3a := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3b := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3b)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3c := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3d := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3e := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s 0x3f := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions[idx]!) 0x3f)

def kzgrootsofunityqualifiedDecodeStarts3 : List Nat := [0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f]

theorem kzgrootsofunityqualifiedDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgrootsofunityqualifiedDecodeStarts3) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s) (agrees_3f s profile) (
      (by simp)))))))))))))))))) off h

end Crypto.RISCV64.SailPort
