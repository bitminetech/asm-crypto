import Models.BlsXmdRVChunks
import Models.RISCV64SailDecodePoly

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

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x28 := by
  sail_decode16 (0xb05#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x29 := by
  sail_decode16 (0x305#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2a := by
  sail_decode16 (0x1e7d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2b := by
  sail_decode32 (0xfe0e19e3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2c := by
  sail_decode32 (0x11b8e93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2d := by
  sail_decode32 (0x150a0513#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2e := by
  sail_decode32 (0x18e8f13#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x2f := by
  sail_decode32 (0x1e53023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x30 := by
  sail_decode16 (0x4f61#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x31 := by
  sail_decode32 (0x1e53423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x32 := by
  sail_decode32 (0x1d53823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x33 := by
  sail_decode32 (0x40a0593#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x34 := by
  sail_decode32 (0xfcdef0ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x35 := by
  sail_decode32 (0x2000b93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x36 := by
  sail_decode16 (0xa839#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x37 := by
  sail_decode32 (0x40a0313#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x38 := by
  sail_decode16 (0x8e5e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x39 := by
  sail_decode32 (0xe0b63#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x3a := by
  sail_decode32 (0xb4283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s 0x3b := by
  sail_decode32 (0x530023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions[idx]!) 0x3b)

def blsxmdrunnerDecodeStarts2 : List Nat := [0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b]

theorem blsxmdrunnerDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsxmdrunnerDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s) (agrees_3b s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
