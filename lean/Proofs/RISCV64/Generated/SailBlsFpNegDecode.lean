import Models.BlsFpNegImage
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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 0 := by
  sail_decode16 (0x6194#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 0)

private theorem negation_agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 1 := by
  sail_decode16 (0x6598#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 1)

private theorem negation_agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 2 := by
  sail_decode16 (0x699c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 2)

private theorem negation_agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 3 := by
  sail_decode32 (0x185b803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 3)

private theorem negation_agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 4 := by
  sail_decode32 (0x205b883#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 4)

private theorem negation_agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 5 := by
  sail_decode32 (0x285b283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 5)

private theorem negation_agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 6 := by
  sail_decode32 (0xe6e333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 6)

private theorem negation_agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 7 := by
  sail_decode32 (0xf36333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 7)

private theorem negation_agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 8 := by
  sail_decode32 (0x1036333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 8)

private theorem negation_agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 9 := by
  sail_decode32 (0x1136333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 9)

private theorem negation_agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 10 := by
  sail_decode32 (0x536333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 10)

private theorem negation_agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 11 := by
  sail_decode32 (0x603333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 11)

private theorem negation_agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 12 := by
  sail_decode32 (0x40600333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 12)

private theorem negation_agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 13 := by
  sail_decode32 (0xa597#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 13)

private theorem negation_agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 14 := by
  sail_decode32 (0x78a58593#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 14)

private theorem negation_agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 15 := by
  sail_decode16 (0x4381#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 15)

private theorem negation_agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 16 := by
  sail_decode32 (0x5be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 16)

private theorem negation_agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 17 := by
  sail_decode32 (0xde3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 17)

private theorem negation_agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 18 := by
  sail_decode32 (0x40de0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 18)

private theorem negation_agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 19 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 19)

private theorem negation_agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 20 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 20)

private theorem negation_agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 21 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 21)

private theorem negation_agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 22 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 22)

private theorem negation_agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 23 := by
  sail_decode32 (0x1c53023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 23)

private theorem negation_agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 24 := by
  sail_decode32 (0x85be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 24)

private theorem negation_agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 25 := by
  sail_decode32 (0xee3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 25)

private theorem negation_agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 26 := by
  sail_decode32 (0x40ee0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 26)

private theorem negation_agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 27 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 27)

private theorem negation_agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 28 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 28)

private theorem negation_agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 29 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 29)

private theorem negation_agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 30 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 30)

private theorem negation_agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 31 := by
  sail_decode32 (0x1c53423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 31)

private theorem negation_agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 32 := by
  sail_decode32 (0x105be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 32)

private theorem negation_agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 33 := by
  sail_decode32 (0xfe3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 33)

private theorem negation_agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 34 := by
  sail_decode32 (0x40fe0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 34)

private theorem negation_agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 35 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 35)

private theorem negation_agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 36 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 36)

private theorem negation_agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 37 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 37)

private theorem negation_agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 38 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 38)

private theorem negation_agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 39 := by
  sail_decode32 (0x1c53823#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 39)

private theorem negation_agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 40 := by
  sail_decode32 (0x185be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 40)

private theorem negation_agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 41 := by
  sail_decode32 (0x10e3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 41)

private theorem negation_agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 42 := by
  sail_decode32 (0x410e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 42)

private theorem negation_agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 43 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 43)

private theorem negation_agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 44 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 44)

private theorem negation_agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 45 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 45)

private theorem negation_agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 46 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 46)

private theorem negation_agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 47 := by
  sail_decode32 (0x1c53c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 47)

private theorem negation_agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 48 := by
  sail_decode32 (0x205be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 48)

private theorem negation_agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 49 := by
  sail_decode32 (0x11e3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 49)

private theorem negation_agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 50 := by
  sail_decode32 (0x411e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 50)

private theorem negation_agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 51 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 51)

private theorem negation_agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 52 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 52)

private theorem negation_agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 53 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 53)

private theorem negation_agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 54 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 54)

private theorem negation_agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 55 := by
  sail_decode32 (0x3c53023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 55)

private theorem negation_agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 56 := by
  sail_decode32 (0x285be03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 56)

private theorem negation_agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 57 := by
  sail_decode32 (0x5e3eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 57)

private theorem negation_agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 58 := by
  sail_decode32 (0x405e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 58)

private theorem negation_agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 59 := by
  sail_decode32 (0x7e3f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 59)

private theorem negation_agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 60 := by
  sail_decode32 (0x407e0e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 60)

private theorem negation_agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 61 := by
  sail_decode32 (0x1eee3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 61)

private theorem negation_agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 62 := by
  sail_decode32 (0x6e7e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 62)

private theorem negation_agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 63 := by
  sail_decode32 (0x3c53423#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 63)

private theorem negation_agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s 64 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions[idx]!) 64)

def blsFpNegStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

theorem blsFpNegDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsFpNegStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_15 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_17 s profile) (
   (by simp)))))))))))))))))))) off h

def blsFpNegStarts1 : List Nat := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

theorem blsFpNegDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsFpNegStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_31 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_35 s profile) (
   (by simp)))))))))))))))))))) off h

def blsFpNegStarts2 : List Nat := [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]

theorem blsFpNegDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsFpNegStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_47 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_53 s profile) (
   (by simp)))))))))))))))))))) off h

def blsFpNegStarts3 : List Nat := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]

theorem blsFpNegDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsFpNegStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_54 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_55 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_56 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_57 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_58 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_59 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_60 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_61 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_62 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_63 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s) (negation_agrees_64 s profile) (
   (by simp))))))))))))) off h

def blsFpNegStarts : List Nat := blsFpNegStarts0 ++ blsFpNegStarts1 ++ blsFpNegStarts2 ++ blsFpNegStarts3

theorem blsFpNegDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsFpNegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off := by
  unfold blsFpNegStarts at h
  rcases List.mem_append.mp h with h012 | h3
  · rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact blsFpNegDecodePart0 s profile off h0
      · exact blsFpNegDecodePart1 s profile off h1
    · exact blsFpNegDecodePart2 s profile off h2
  · exact blsFpNegDecodePart3 s profile off h3

end Crypto.RISCV64.SailPort
