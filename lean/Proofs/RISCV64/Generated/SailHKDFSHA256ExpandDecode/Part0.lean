import Models.RISCV64SailDecodeHMAC
import Models.HKDFSHA256Image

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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x0 := by
  sail_decode16 (0x7155#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x2 := by
  sail_decode16 (0xf086#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x4 := by
  sail_decode16 (0xf4a2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x4)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x6 := by
  sail_decode16 (0xf8a6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x6)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x8 := by
  sail_decode16 (0xfcca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xa := by
  sail_decode16 (0xe14e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc := by
  sail_decode16 (0xe552#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xe := by
  sail_decode16 (0xe956#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xe)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x10 := by
  sail_decode16 (0xed5a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x10)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x12 := by
  sail_decode16 (0xf15e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x12)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x14 := by
  sail_decode16 (0xf562#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x14)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x16 := by
  sail_decode16 (0xf966#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x16)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x18 := by
  sail_decode16 (0xfd6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x18)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1a := by
  sail_decode16 (0xe1ee#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1a)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c := by
  sail_decode16 (0x84aa#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e := by
  sail_decode16 (0x892e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x20 := by
  sail_decode16 (0x89b6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x20)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x22 := by
  sail_decode16 (0x8a3a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x22)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x24 := by
  sail_decode32 (0x63a83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x24)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x28 := by
  sail_decode16 (0x4509#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x28)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x2a := by
  sail_decode16 (0x6289#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x2a)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x2c := by
  sail_decode16 (0x1281#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x2c)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x2e := by
  sail_decode32 (0x1952ef63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x2e)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x32 := by
  sail_decode16 (0x4505#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x32)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x34 := by
  sail_decode32 (0x1093b83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x34)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x38 := by
  sail_decode32 (0x9b283#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x38)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x3c := by
  sail_decode32 (0x8100313#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x3c)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x40 := by
  sail_decode32 (0x1862e663#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x40)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x44 := by
  sail_decode32 (0x406282b3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x44)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x48 := by
  sail_decode32 (0x1972e263#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x48)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x4c := by
  sail_decode32 (0xa3283#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x4c)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x50 := by
  sail_decode16 (0x4361#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x50)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x52 := by
  sail_decode32 (0x1662ed63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x52)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x56 := by
  sail_decode32 (0x406282b3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x56)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x5a := by
  sail_decode32 (0x1752e963#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x5a)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x5e := by
  sail_decode16 (0x8526#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x5e)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x60 := by
  sail_decode16 (0x858a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x60)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x62 := by
  sail_decode32 (0x18e000ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x62)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x66 := by
  sail_decode32 (0x893f03#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x66)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x6a := by
  sail_decode16 (0x9f4a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x6a)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x6c := by
  sail_decode32 (0x8098e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x6c)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x70 := by
  sail_decode16 (0x835e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x70)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x72 := by
  sail_decode16 (0x4fa1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x72)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x74 := by
  sail_decode32 (0x1f36a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x74)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x78 := by
  sail_decode32 (0xf3f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x78)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x7c := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x7c)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x80 := by
  sail_decode16 (0xf21#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x80)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x82 := by
  sail_decode16 (0xea1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x82)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x84 := by
  sail_decode16 (0x1361#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x84)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x86 := by
  sail_decode16 (0xb7f5#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x86)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x88 := by
  sail_decode32 (0x30a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x88)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x8c := by
  sail_decode32 (0xf4f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x8c)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x90 := by
  sail_decode32 (0x1fe8023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x90)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x94 := by
  sail_decode16 (0xf05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x94)

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x96 := by
  sail_decode16 (0xe85#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x96)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x98 := by
  sail_decode16 (0x137d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x98)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x9a := by
  sail_decode16 (0xb7fd#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x9a)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x9c := by
  sail_decode16 (0x42e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x9c)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x9e := by
  sail_decode32 (0x5a3423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x9e)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xa2 := by
  sail_decode32 (0x15a3823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xa2)

private theorem agrees_a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xa6 := by
  sail_decode32 (0x9b283#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xa6)

private theorem agrees_aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xaa := by
  sail_decode16 (0x12e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xaa)

private theorem agrees_ac (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xac := by
  sail_decode32 (0x59b423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xac)

private theorem agrees_b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xb0 := by
  sail_decode16 (0x4b05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xb0)

private theorem agrees_b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xb2 := by
  sail_decode16 (0x4c01#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xb2)

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xb4 := by
  sail_decode32 (0x18a0c93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xb4)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xb8 := by
  sail_decode32 (0xd8ed37#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xb8)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xbc := by
  sail_decode32 (0x8d9d0d13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xbc)

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc0 := by
  sail_decode16 (0xd36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc0)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc2 := by
  sail_decode32 (0xb1bd0d13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc2)

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc6 := by
  sail_decode16 (0xd36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc6)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc8 := by
  sail_decode32 (0x363d0d13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc8)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xcc := by
  sail_decode16 (0xd32#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xcc)

private theorem agrees_ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xce := by
  sail_decode32 (0x636d0d13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xce)

private theorem agrees_d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xd2 := by
  sail_decode32 (0xf5c7c63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xd2)

def hkdfsha256expandDecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x28, 0x2a, 0x2c, 0x2e, 0x32, 0x34, 0x38, 0x3c, 0x40, 0x44, 0x48, 0x4c, 0x50, 0x52, 0x56, 0x5a, 0x5e, 0x60, 0x62, 0x66, 0x6a, 0x6c, 0x70, 0x72, 0x74, 0x78, 0x7c, 0x80, 0x82, 0x84, 0x86, 0x88, 0x8c, 0x90, 0x94, 0x96, 0x98, 0x9a, 0x9c, 0x9e, 0xa2, 0xa6, 0xaa, 0xac, 0xb0, 0xb2, 0xb4, 0xb8, 0xbc, 0xc0, 0xc2, 0xc6, 0xc8, 0xcc, 0xce, 0xd2]

theorem hkdfsha256expandDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hkdfsha256expandDecodeStarts0) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_10 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_12 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_14 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_16 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_18 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_20 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_22 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_24 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_28 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_2a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_2c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_2e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_32 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_34 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_38 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_3c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_40 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_44 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_48 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_4c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_50 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_52 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_56 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_5a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_5e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_60 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_62 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_66 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_6a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_6c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_70 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_72 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_74 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_78 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_7c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_80 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_82 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_84 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_86 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_88 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_8c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_90 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_94 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_96 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_98 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_9a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_9c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_9e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_a2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_a6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_aa s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_ac s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_b0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_b2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_b4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_b8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_bc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_c0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_c2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_c6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_c8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_cc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_ce s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_d2 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
