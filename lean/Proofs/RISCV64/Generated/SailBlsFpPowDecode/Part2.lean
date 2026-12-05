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

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x2c := by
  sail_decode16 (0x42c1#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x2d := by
  sail_decode32 (0xfe59e6e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x2e := by
  sail_decode32 (0x5f00993#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x2f := by
  sail_decode32 (0x49d293#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x30 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x31 := by
  sail_decode16 (0x92ca#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x32 := by
  sail_decode32 (0x2b283#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x33 := by
  sail_decode32 (0x299313#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x34 := by
  sail_decode32 (0x62d2b3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x35 := by
  sail_decode32 (0xf2fa93#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x36 := by
  sail_decode32 (0x20a9763#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x37 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x38 := by
  sail_decode32 (0xfe09d1e3#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x39 := by
  sail_decode32 (0xae97#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3a := by
  sail_decode32 (0x5fae8e93#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3b := by
  sail_decode32 (0x38e8e93#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3b)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3c := by
  sail_decode16 (0x8f0a#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3d := by
  sail_decode16 (0x4399#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3e := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x3f := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x3f)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x40 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s 0x41 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFpPow.RISCV64.project
    agrees ((fun idx => Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions[idx]!) 0x41)

def blsfppowDecodeStarts2 : List Nat := [0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x40, 0x41]

theorem blsfppowDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfppowDecodeStarts2) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_3f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s) (agrees_41 s profile) (
      (by simp)))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
