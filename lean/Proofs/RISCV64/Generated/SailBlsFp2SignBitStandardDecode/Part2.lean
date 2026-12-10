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

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x28 := by
  sail_decode16 (0x6462#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x29 := by
  sail_decode16 (0x7482#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2a := by
  sail_decode16 (0x7922#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2b := by
  sail_decode16 (0x79c2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2c := by
  sail_decode16 (0x7a62#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2d := by
  sail_decode16 (0x6a86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2e := by
  sail_decode16 (0x6b26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x2f := by
  sail_decode16 (0x6bc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x30 := by
  sail_decode16 (0x6c66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x31 := by
  sail_decode16 (0x7c86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x32 := by
  sail_decode16 (0x7d26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x33 := by
  sail_decode16 (0x7dc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x34 := by
  sail_decode16 (0x6109#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s 0x35 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))[idx]!) 0x35)

def blsfp2signbitstandardDecodeStarts2 : List Nat := [0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35]

theorem blsfp2signbitstandardDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp2signbitstandardDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s) (agrees_35 s profile) (
      (by simp)))))))))))))))) off h

end Crypto.RISCV64.SailPort
