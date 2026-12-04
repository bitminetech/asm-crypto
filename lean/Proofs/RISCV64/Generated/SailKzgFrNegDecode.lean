import Models.KzgFrNegImage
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

private theorem negation_agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 0 := by
  sail_decode16 (0x6194#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 0)

private theorem negation_agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 1 := by
  sail_decode16 (0x6598#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 1)

private theorem negation_agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 2 := by
  sail_decode16 (0x699c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 2)

private theorem negation_agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 3 := by
  sail_decode32 (0x185b803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 3)

private theorem negation_agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 4 := by
  sail_decode32 (0xe6e333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 4)

private theorem negation_agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 5 := by
  sail_decode32 (0xf36333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 5)

private theorem negation_agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 6 := by
  sail_decode32 (0x1036333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 6)

private theorem negation_agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 7 := by
  sail_decode32 (0x603333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 7)

private theorem negation_agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 8 := by
  sail_decode32 (0x40600333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 8)

private theorem negation_agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 9 := by
  sail_decode32 (0x4597#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 9)

private theorem negation_agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 10 := by
  sail_decode32 (0x4ca58593#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 10)

private theorem negation_agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 11 := by
  sail_decode16 (0x4381#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 11)

private theorem negation_agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 12 := by
  sail_decode32 (0x5be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 12)

private theorem negation_agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 13 := by
  sail_decode32 (0xde3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 13)

private theorem negation_agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 14 := by
  sail_decode32 (0x40de0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 14)

private theorem negation_agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 15 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 15)

private theorem negation_agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 16 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 16)

private theorem negation_agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 17 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 17)

private theorem negation_agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 18 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 18)

private theorem negation_agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 19 := by
  sail_decode32 (0x1c53023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 19)

private theorem negation_agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 20 := by
  sail_decode32 (0x85be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 20)

private theorem negation_agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 21 := by
  sail_decode32 (0xee3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 21)

private theorem negation_agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 22 := by
  sail_decode32 (0x40ee0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 22)

private theorem negation_agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 23 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 23)

private theorem negation_agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 24 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 24)

private theorem negation_agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 25 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 25)

private theorem negation_agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 26 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 26)

private theorem negation_agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 27 := by
  sail_decode32 (0x1c53423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 27)

private theorem negation_agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 28 := by
  sail_decode32 (0x105be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 28)

private theorem negation_agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 29 := by
  sail_decode32 (0xfe3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 29)

private theorem negation_agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 30 := by
  sail_decode32 (0x40fe0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 30)

private theorem negation_agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 31 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 31)

private theorem negation_agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 32 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 32)

private theorem negation_agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 33 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 33)

private theorem negation_agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 34 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 34)

private theorem negation_agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 35 := by
  sail_decode32 (0x1c53823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 35)

private theorem negation_agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 36 := by
  sail_decode32 (0x185be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 36)

private theorem negation_agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 37 := by
  sail_decode32 (0x10e3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 37)

private theorem negation_agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 38 := by
  sail_decode32 (0x410e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 38)

private theorem negation_agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 39 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 39)

private theorem negation_agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 40 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 40)

private theorem negation_agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 41 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 41)

private theorem negation_agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 42 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 42)

private theorem negation_agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 43 := by
  sail_decode32 (0x1c53c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 43)

private theorem negation_agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s 44 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions[idx]!) 44)

def kzgFrNegStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

theorem kzgFrNegDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrNegStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_15 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_17 s profile) (
   (by simp)))))))))))))))))))) off h

def kzgFrNegStarts1 : List Nat := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

theorem kzgFrNegDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrNegStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_31 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_35 s profile) (
   (by simp)))))))))))))))))))) off h

def kzgFrNegStarts2 : List Nat := [36, 37, 38, 39, 40, 41, 42, 43, 44]

theorem kzgFrNegDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrNegStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s) (negation_agrees_44 s profile) (
   (by simp))))))))))) off h

def kzgFrNegStarts : List Nat := kzgFrNegStarts0 ++ kzgFrNegStarts1 ++ kzgFrNegStarts2

theorem kzgFrNegDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrNegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgFrNeg.riscvInstructions) s off := by
  unfold kzgFrNegStarts at h
  rcases List.mem_append.mp h with h01 | h2
  · rcases List.mem_append.mp h01 with h0 | h1
    · exact kzgFrNegDecodePart0 s profile off h0
    · exact kzgFrNegDecodePart1 s profile off h1
  · exact kzgFrNegDecodePart2 s profile off h2

end Crypto.RISCV64.SailPort
