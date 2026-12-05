import Models.RISCV64SailDecodePoly
import Models.BlsFp2SignBitImage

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

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0xf := by
  sail_decode16 (0x892e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x10 := by
  sail_decode16 (0x850a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x11 := by
  sail_decode16 (0x85ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x12 := by
  sail_decode32 (0xa2dfe0ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x13 := by
  sail_decode16 (0x28#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x13)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x14 := by
  sail_decode32 (0x3090593#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x15 := by
  sail_decode32 (0xa23fe0ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x16 := by
  sail_decode32 (0x3090e93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x17 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x17)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x18 := by
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x19 := by
  sail_decode32 (0xeb303#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1a := by
  sail_decode32 (0x62e2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1b := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1c := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1d := by
  sail_decode32 (0xfe039ae3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1d)

def blsfp2signbitDecodeStarts1 : List Nat := [0xf, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d]

theorem blsfp2signbitDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp2signbitDecodeStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_13 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_17 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1d s profile) (
      (by simp))))))))))))))))) off h

end Crypto.RISCV64.SailPort
