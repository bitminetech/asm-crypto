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

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1e := by
  sail_decode32 (0x5032b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x1f := by
  sail_decode16 (0x12fd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x20 := by
  sail_decode16 (0x6302#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x21 := by
  sail_decode16 (0x63a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x22 := by
  sail_decode32 (0x734333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x23 := by
  sail_decode32 (0x537333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x24 := by
  sail_decode32 (0x63c3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x25 := by
  sail_decode32 (0x74b023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x26 := by
  sail_decode16 (0x60c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x27 := by
  sail_decode16 (0x6462#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x28 := by
  sail_decode16 (0x7482#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x29 := by
  sail_decode16 (0x7922#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x2a := by
  sail_decode16 (0x79c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x2b := by
  sail_decode16 (0x7a62#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s 0x2c := by
  sail_decode16 (0x6a86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))[idx]!) 0x2c)

def blsfp2signbitDecodeStarts2 : List Nat := [0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c]

theorem blsfp2signbitDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp2signbitDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s) (agrees_2c s profile) (
      (by simp))))))))))))))))) off h

end Crypto.RISCV64.SailPort
