import Models.BlsFp2SignBitStandardImage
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

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x14 := by
  sail_decode16 (0x2c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x15 := by
  sail_decode32 (0x953fe0ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x16 := by
  sail_decode32 (0x3090e93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x17 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x17)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x18 := by
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x19 := by
  sail_decode32 (0xeb303#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1a := by
  sail_decode32 (0x62e2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1b := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1c := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1d := by
  sail_decode32 (0xfe039ae3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1e := by
  sail_decode32 (0x5032b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x1f := by
  sail_decode16 (0x12fd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x20 := by
  sail_decode16 (0x6302#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x21 := by
  sail_decode16 (0x63a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x22 := by
  sail_decode32 (0x734333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x23 := by
  sail_decode32 (0x537333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x24 := by
  sail_decode32 (0x63c3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x25 := by
  sail_decode32 (0x74b023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x26 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x27 := by
  sail_decode16 (0x60c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x27)

def blsfp2signbitstandardDecodeStarts1 : List Nat := [0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]

theorem blsfp2signbitstandardDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp2signbitstandardDecodeStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_17 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_27 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
