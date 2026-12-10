import Models.Ed25519SubImage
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

private theorem edSub_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 0 := by
  sail_decode16 (0x6114#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 0)

private theorem edSub_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 1 := by
  sail_decode16 (0x6518#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 1)

private theorem edSub_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 2 := by
  sail_decode16 (0x691c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 2)

private theorem edSub_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 3 := by
  sail_decode32 (0x1853803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 3)

private theorem edSub_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 4 := by
  sail_decode16 (0x4e81#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 4)

private theorem edSub_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 5 := by
  sail_decode16 (0x6188#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 5)

private theorem edSub_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 6 := by
  sail_decode32 (0xa6b3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 6)

private theorem edSub_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 7 := by
  sail_decode16 (0x8e89#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 7)

private theorem edSub_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 8 := by
  sail_decode32 (0x1d6b533#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 8)

private theorem edSub_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 9 := by
  sail_decode32 (0x41d686b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 9)

private theorem edSub_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 10 := by
  sail_decode32 (0x756eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 10)

private theorem edSub_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 11 := by
  sail_decode32 (0x85b283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 11)

private theorem edSub_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 12 := by
  sail_decode32 (0x5733b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 12)

private theorem edSub_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 13 := by
  sail_decode32 (0x40570733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 13)

private theorem edSub_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 14 := by
  sail_decode32 (0x1d732b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 14)

private theorem edSub_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 15 := by
  sail_decode32 (0x41d70733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 15)

private theorem edSub_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 16 := by
  sail_decode32 (0x72eeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 16)

private theorem edSub_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 17 := by
  sail_decode32 (0x105b283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 17)

private theorem edSub_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 18 := by
  sail_decode32 (0x57b3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 18)

private theorem edSub_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 19 := by
  sail_decode32 (0x405787b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 19)

private theorem edSub_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 20 := by
  sail_decode32 (0x1d7b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 20)

private theorem edSub_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 21 := by
  sail_decode32 (0x41d787b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 21)

private theorem edSub_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 22 := by
  sail_decode32 (0x72eeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 22)

private theorem edSub_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 23 := by
  sail_decode32 (0x185b283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 23)

private theorem edSub_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 24 := by
  sail_decode32 (0x5833b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 24)

private theorem edSub_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 25 := by
  sail_decode32 (0x40580833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 25)

private theorem edSub_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 26 := by
  sail_decode32 (0x1d832b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 26)

private theorem edSub_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 27 := by
  sail_decode32 (0x41d80833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 27)

private theorem edSub_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 28 := by
  sail_decode32 (0x72eeb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 28)

private theorem edSub_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 29 := by
  sail_decode32 (0x41d00eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 29)

private theorem edSub_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 30 := by
  sail_decode32 (0x26efe93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 30)

private theorem edSub_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 31 := by
  sail_decode32 (0x1d6b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 31)

private theorem edSub_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 32 := by
  sail_decode32 (0x41d686b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 32)

private theorem edSub_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 33 := by
  sail_decode32 (0x573333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 33)

private theorem edSub_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 34 := by
  sail_decode32 (0x40570733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 34)

private theorem edSub_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 35 := by
  sail_decode32 (0x67b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 35)

private theorem edSub_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 36 := by
  sail_decode32 (0x406787b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 36)

private theorem edSub_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 37 := by
  sail_decode32 (0x583eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 37)

private theorem edSub_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 38 := by
  sail_decode32 (0x40580833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 38)

private theorem edSub_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 39 := by
  sail_decode32 (0x41d00eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 39)

private theorem edSub_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 40 := by
  sail_decode32 (0x26efe93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 40)

private theorem edSub_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 41 := by
  sail_decode32 (0x1d6b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 41)

private theorem edSub_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 42 := by
  sail_decode32 (0x41d686b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 42)

private theorem edSub_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 43 := by
  sail_decode32 (0x573333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 43)

private theorem edSub_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 44 := by
  sail_decode32 (0x40570733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 44)

private theorem edSub_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 45 := by
  sail_decode32 (0x67b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 45)

private theorem edSub_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 46 := by
  sail_decode32 (0x406787b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 46)

private theorem edSub_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 47 := by
  sail_decode32 (0x583eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 47)

private theorem edSub_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 48 := by
  sail_decode32 (0x40580833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 48)

private theorem edSub_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 49 := by
  sail_decode16 (0xe214#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 49)

private theorem edSub_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 50 := by
  sail_decode16 (0xe618#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 50)

private theorem edSub_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 51 := by
  sail_decode16 (0xea1c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 51)

private theorem edSub_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 52 := by
  sail_decode32 (0x1063c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 52)

private theorem edSub_agrees_53 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 53 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 53)

private theorem edSub_agrees_54 (s : RegisterMachine) (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s 54 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions[idx]!) 54)

def edSubStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem edSubDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ edSubStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def edSubStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem edSubDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ edSubStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def edSubStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem edSubDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ edSubStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def edSubStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54]

theorem edSubDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ edSubStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_53 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions) s) (edSub_agrees_54 s profile) (
   (by simp))))))))) off h

end Crypto.RISCV64.SailPort
