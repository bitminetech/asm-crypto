import Models.BlsG1NegImage
import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | later
  · exact h
  · exact hs off later

private theorem g1_neg_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 0 := by
  sail_decode16 (0x7159#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 0)

private theorem g1_neg_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 1 := by
  sail_decode16 (0xe006#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 1)

private theorem g1_neg_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 2 := by
  sail_decode16 (0xe422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 2)

private theorem g1_neg_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 3 := by
  sail_decode16 (0xe826#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 3)

private theorem g1_neg_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 4 := by
  sail_decode16 (0xec4a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 4)

private theorem g1_neg_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 5 := by
  sail_decode16 (0xf04e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 5)

private theorem g1_neg_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 6 := by
  sail_decode16 (0xf452#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 6)

private theorem g1_neg_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 7 := by
  sail_decode16 (0xf856#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 7)

private theorem g1_neg_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 8 := by
  sail_decode16 (0xfc5a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 8)

private theorem g1_neg_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 9 := by
  sail_decode16 (0xe0de#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 9)

private theorem g1_neg_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 10 := by
  sail_decode16 (0xe4e2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 10)

private theorem g1_neg_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 11 := by
  sail_decode16 (0xe8e6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 11)

private theorem g1_neg_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 12 := by
  sail_decode16 (0xecea#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 12)

private theorem g1_neg_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 13 := by
  sail_decode16 (0xf0ee#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 13)

private theorem g1_neg_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 14 := by
  sail_decode16 (0x84aa#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 14)

private theorem g1_neg_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 15 := by
  sail_decode16 (0x892e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 15)

private theorem g1_neg_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 16 := by
  sail_decode16 (0x8ea6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 16)

private theorem g1_neg_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 17 := by
  sail_decode16 (0x8f4a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 17)

private theorem g1_neg_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 18 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 18)

private theorem g1_neg_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 19 := by
  sail_decode32 (0xebe03#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 19)

private theorem g1_neg_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 20 := by
  sail_decode32 (0x1cf3023#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 20)

private theorem g1_neg_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 21 := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 21)

private theorem g1_neg_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 22 := by
  sail_decode16 (0xf21#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 22)

private theorem g1_neg_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 23 := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 23)

private theorem g1_neg_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 24 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 24)

private theorem g1_neg_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 25 := by
  sail_decode32 (0x6048e93#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 25)

private theorem g1_neg_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 26 := by
  sail_decode32 (0x6090f13#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 26)

private theorem g1_neg_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 27 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 27)

private theorem g1_neg_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 28 := by
  sail_decode32 (0xebe03#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 28)

private theorem g1_neg_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 29 := by
  sail_decode32 (0x1cf3023#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 29)

private theorem g1_neg_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 30 := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 30)

private theorem g1_neg_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 31 := by
  sail_decode16 (0xf21#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 31)

private theorem g1_neg_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 32 := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 32)

private theorem g1_neg_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 33 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 33)

private theorem g1_neg_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 34 := by
  sail_decode32 (0x3090513#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 34)

private theorem g1_neg_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 35 := by
  sail_decode32 (0x3048593#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 35)

private theorem g1_neg_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 36 := by
  sail_decode32 (0xef4fe0ef#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 36)

private theorem g1_neg_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 37 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 37)

private theorem g1_neg_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 38 := by
  sail_decode16 (0x6082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 38)

private theorem g1_neg_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 39 := by
  sail_decode16 (0x6422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 39)

private theorem g1_neg_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 40 := by
  sail_decode16 (0x64c2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 40)

private theorem g1_neg_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 41 := by
  sail_decode16 (0x6962#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 41)

private theorem g1_neg_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 42 := by
  sail_decode16 (0x7982#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 42)

private theorem g1_neg_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 43 := by
  sail_decode16 (0x7a22#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 43)

private theorem g1_neg_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 44 := by
  sail_decode16 (0x7ac2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 44)

private theorem g1_neg_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 45 := by
  sail_decode16 (0x7b62#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 45)

private theorem g1_neg_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 46 := by
  sail_decode16 (0x6b86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 46)

private theorem g1_neg_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 47 := by
  sail_decode16 (0x6c26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 47)

private theorem g1_neg_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 48 := by
  sail_decode16 (0x6cc6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 48)

private theorem g1_neg_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 49 := by
  sail_decode16 (0x6d66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 49)

private theorem g1_neg_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 50 := by
  sail_decode16 (0x7d86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 50)

private theorem g1_neg_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 51 := by
  sail_decode16 (0x6165#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 51)

private theorem g1_neg_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s 52 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions[i]!) 52)

def blsG1NegStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem blsG1NegDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsG1NegStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def blsG1NegStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem blsG1NegDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsG1NegStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def blsG1NegStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem blsG1NegDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsG1NegStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def blsG1NegStarts3 : List Nat := [48, 49, 50, 51, 52]

theorem blsG1NegDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsG1NegStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s) (g1_neg_agrees_52 s profile) (
   (by simp))))))) off h

def blsG1NegStarts : List Nat := blsG1NegStarts0 ++ blsG1NegStarts1 ++ blsG1NegStarts2 ++ blsG1NegStarts3

theorem blsG1NegDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsG1NegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.riscvInstructions) s off := by
  unfold blsG1NegStarts at h
  simp only [List.mem_append] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · exact blsG1NegDecodePart0 s profile off h0
  · exact blsG1NegDecodePart1 s profile off h1
  · exact blsG1NegDecodePart2 s profile off h2
  · exact blsG1NegDecodePart3 s profile off h3

end Crypto.RISCV64.SailPort
