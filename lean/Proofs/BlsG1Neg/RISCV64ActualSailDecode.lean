import Proofs.BlsG1Neg.RISCV64ActualCode
import Models.RISCV64SailDecodePoly
namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) : ∀ off ∈ start :: starts, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | later
  · exact h
  · exact hs off later

private theorem actual_g1_neg_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 0 := by
  sail_decode16 (0x7135#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 0)

private theorem actual_g1_neg_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 1 := by
  sail_decode16 (0xf806#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 1)

private theorem actual_g1_neg_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 2 := by
  sail_decode16 (0xfc22#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 2)

private theorem actual_g1_neg_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 3 := by
  sail_decode16 (0xe0a6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 3)

private theorem actual_g1_neg_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 4 := by
  sail_decode16 (0xe4ca#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 4)

private theorem actual_g1_neg_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 5 := by
  sail_decode16 (0xe8ce#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 5)

private theorem actual_g1_neg_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 6 := by
  sail_decode16 (0xecd2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 6)

private theorem actual_g1_neg_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 7 := by
  sail_decode16 (0xf0d6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 7)

private theorem actual_g1_neg_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 8 := by
  sail_decode16 (0xf4da#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 8)

private theorem actual_g1_neg_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 9 := by
  sail_decode16 (0xf8de#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 9)

private theorem actual_g1_neg_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 10 := by
  sail_decode16 (0xfce2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 10)

private theorem actual_g1_neg_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 11 := by
  sail_decode16 (0xe166#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 11)

private theorem actual_g1_neg_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 12 := by
  sail_decode16 (0xe56a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 12)

private theorem actual_g1_neg_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 13 := by
  sail_decode16 (0xe96e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 13)

private theorem actual_g1_neg_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 14 := by
  sail_decode16 (0x84aa#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 14)

private theorem actual_g1_neg_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 15 := by
  sail_decode16 (0x892e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 15)

private theorem actual_g1_neg_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 16 := by
  sail_decode16 (0x8ea6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 16)

private theorem actual_g1_neg_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 17 := by
  sail_decode16 (0x8f4a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 17)

private theorem actual_g1_neg_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 18 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 18)

private theorem actual_g1_neg_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 19 := by
  sail_decode32 (0xebe03#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 19)

private theorem actual_g1_neg_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 20 := by
  sail_decode32 (0x1cf3023#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 20)

private theorem actual_g1_neg_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 21 := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 21)

private theorem actual_g1_neg_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 22 := by
  sail_decode16 (0xf21#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 22)

private theorem actual_g1_neg_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 23 := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 23)

private theorem actual_g1_neg_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 24 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 24)

private theorem actual_g1_neg_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 25 := by
  sail_decode32 (0x6048e93#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 25)

private theorem actual_g1_neg_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 26 := by
  sail_decode32 (0x6090f13#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 26)

private theorem actual_g1_neg_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 27 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 27)

private theorem actual_g1_neg_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 28 := by
  sail_decode32 (0xebe03#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 28)

private theorem actual_g1_neg_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 29 := by
  sail_decode32 (0x1cf3023#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 29)

private theorem actual_g1_neg_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 30 := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 30)

private theorem actual_g1_neg_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 31 := by
  sail_decode16 (0xf21#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 31)

private theorem actual_g1_neg_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 32 := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 32)

private theorem actual_g1_neg_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 33 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 33)

private theorem actual_g1_neg_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 34 := by
  sail_decode32 (0x3048e93#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 34)

private theorem actual_g1_neg_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 35 := by
  sail_decode16 (0x8f0a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 35)

private theorem actual_g1_neg_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 36 := by
  sail_decode16 (0x4399#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 36)

private theorem actual_g1_neg_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 37 := by
  sail_decode32 (0xebe03#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 37)

private theorem actual_g1_neg_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 38 := by
  sail_decode32 (0x1cf3023#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 38)

private theorem actual_g1_neg_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 39 := by
  sail_decode16 (0xea1#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 39)

private theorem actual_g1_neg_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 40 := by
  sail_decode16 (0xf21#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 40)

private theorem actual_g1_neg_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 41 := by
  sail_decode16 (0x13fd#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 41)

private theorem actual_g1_neg_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 42 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 42)

private theorem actual_g1_neg_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 43 := by
  sail_decode16 (0x850a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 43)

private theorem actual_g1_neg_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 44 := by
  sail_decode32 (0x3090593#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 44)

private theorem actual_g1_neg_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 45 := by
  sail_decode32 (0x5bd0a0ef#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 45)

private theorem actual_g1_neg_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 46 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 46)

private theorem actual_g1_neg_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 47 := by
  sail_decode16 (0x70c2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 47)

private theorem actual_g1_neg_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 48 := by
  sail_decode16 (0x7462#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 48)

private theorem actual_g1_neg_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 49 := by
  sail_decode16 (0x6486#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 49)

private theorem actual_g1_neg_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 50 := by
  sail_decode16 (0x6926#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 50)

private theorem actual_g1_neg_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 51 := by
  sail_decode16 (0x69c6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 51)

private theorem actual_g1_neg_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 52 := by
  sail_decode16 (0x6a66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 52)

private theorem actual_g1_neg_53 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 53 := by
  sail_decode16 (0x7a86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 53)

private theorem actual_g1_neg_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 54 := by
  sail_decode16 (0x7b26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 54)

private theorem actual_g1_neg_55 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 55 := by
  sail_decode16 (0x7bc6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 55)

private theorem actual_g1_neg_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 56 := by
  sail_decode16 (0x7c66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 56)

private theorem actual_g1_neg_57 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 57 := by
  sail_decode16 (0x6c8a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 57)

private theorem actual_g1_neg_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 58 := by
  sail_decode16 (0x6d2a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 58)

private theorem actual_g1_neg_59 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 59 := by
  sail_decode16 (0x6dca#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 59)

private theorem actual_g1_neg_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 60 := by
  sail_decode16 (0x610d#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 60)

private theorem actual_g1_neg_61 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s 61 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image[i]!) 61)

def starts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem part0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ starts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_0 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_1 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_2 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_3 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_4 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_5 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_6 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_7 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_8 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_9 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_10 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_11 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_12 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_13 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_14 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_15 s profile) (by simp))))))))))))))))) off h

def starts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem part1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ starts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_16 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_17 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_18 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_19 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_20 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_21 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_22 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_23 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_24 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_25 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_26 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_27 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_28 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_29 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_30 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_31 s profile) (by simp))))))))))))))))) off h

def starts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem part2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ starts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_32 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_33 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_34 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_35 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_36 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_37 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_38 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_39 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_40 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_41 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_42 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_43 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_44 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_45 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_46 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_47 s profile) (by simp))))))))))))))))) off h

def starts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]

theorem part3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ starts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_48 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_49 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_50 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_51 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_52 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_53 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_54 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_55 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_56 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_57 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_58 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_59 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_60 s profile) (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s) (actual_g1_neg_61 s profile) (by simp))))))))))))))) off h

def actualG1NegStarts : List Nat := starts0 ++ starts1 ++ starts2 ++ starts3

theorem actualG1NegDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ actualG1NegStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsG1Neg.RISCV64Actual.image) s off := by
  unfold actualG1NegStarts at h
  simp only [List.mem_append] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · exact part0 s profile off h0
  · exact part1 s profile off h1
  · exact part2 s profile off h2
  · exact part3 s profile off h3

end Crypto.RISCV64.SailPort
