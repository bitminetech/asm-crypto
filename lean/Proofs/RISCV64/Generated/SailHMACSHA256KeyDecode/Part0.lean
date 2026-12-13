import Models.RISCV64SailDecodeHMAC
import Models.HMACSHA256Image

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
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x0 := by
  sail_decode16 (0x7159#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x2 := by
  sail_decode16 (0xe006#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x4 := by
  sail_decode16 (0xe422#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x4)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x6 := by
  sail_decode16 (0xe826#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x6)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x8 := by
  sail_decode16 (0xec4a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xa := by
  sail_decode16 (0xf04e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xc := by
  sail_decode16 (0xf452#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xc)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xe := by
  sail_decode16 (0xf856#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xe)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x10 := by
  sail_decode16 (0xfc5a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x10)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x12 := by
  sail_decode16 (0xe0de#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x12)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x14 := by
  sail_decode16 (0xe4e2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x14)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x16 := by
  sail_decode16 (0xe8e6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x16)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x18 := by
  sail_decode16 (0xecea#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x18)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x1a := by
  sail_decode16 (0xf0ee#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x1a)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x1c := by
  sail_decode16 (0x84aa#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x1c)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x1e := by
  sail_decode16 (0x892e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x1e)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x20 := by
  sail_decode32 (0x93023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x20)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x24 := by
  sail_decode32 (0x93423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x24)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x28 := by
  sail_decode32 (0x93823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x28)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x2c := by
  sail_decode32 (0x93c23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x2c)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x30 := by
  sail_decode32 (0x2093023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x30)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x34 := by
  sail_decode32 (0x2093423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x34)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x38 := by
  sail_decode32 (0x2093823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x38)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x3c := by
  sail_decode32 (0x2093c23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x3c)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x40 := by
  sail_decode32 (0x104b303#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x40)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x44 := by
  sail_decode32 (0x4000293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x44)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x48 := by
  sail_decode32 (0x262ed63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x48)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x4c := by
  sail_decode32 (0x84bf03#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x4c)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x50 := by
  sail_decode16 (0x9f26#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x50)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x52 := by
  sail_decode16 (0x8eca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x52)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x54 := by
  sail_decode16 (0x4fa1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x54)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x56 := by
  sail_decode32 (0x1f36a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x56)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x5a := by
  sail_decode32 (0xf3f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x5a)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x5e := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x5e)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x62 := by
  sail_decode16 (0xf21#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x62)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x64 := by
  sail_decode16 (0xea1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x64)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x66 := by
  sail_decode16 (0x1361#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x66)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x68 := by
  sail_decode16 (0xb7f5#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x68)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x6a := by
  sail_decode32 (0x30a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x6a)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x6e := by
  sail_decode32 (0xf4f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x6e)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x72 := by
  sail_decode32 (0x1fe8023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x72)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x76 := by
  sail_decode16 (0xf05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x76)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x78 := by
  sail_decode16 (0xe85#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x78)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x7a := by
  sail_decode16 (0x137d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x7a)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x7c := by
  sail_decode16 (0xb7fd#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x7c)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x7e := by
  sail_decode16 (0x4501#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x7e)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x80 := by
  sail_decode16 (0xa029#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x80)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x82 := by
  sail_decode16 (0x8526#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x82)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x84 := by
  sail_decode16 (0x85ca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x84)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x86 := by
  sail_decode32 (0x8eaff0ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x86)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x8a := by
  sail_decode16 (0x6082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x8a)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x8c := by
  sail_decode16 (0x6422#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x8c)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x8e := by
  sail_decode16 (0x64c2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x8e)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x90 := by
  sail_decode16 (0x6962#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x90)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x92 := by
  sail_decode16 (0x7982#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x92)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x94 := by
  sail_decode16 (0x7a22#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x94)

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x96 := by
  sail_decode16 (0x7ac2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x96)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x98 := by
  sail_decode16 (0x7b62#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x98)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x9a := by
  sail_decode16 (0x6b86#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x9a)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x9c := by
  sail_decode16 (0x6c26#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x9c)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0x9e := by
  sail_decode16 (0x6cc6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0x9e)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xa0 := by
  sail_decode16 (0x6d66#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xa0)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xa2 := by
  sail_decode16 (0x7d86#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xa2)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xa4 := by
  sail_decode16 (0x6165#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xa4)

private theorem agrees_a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s 0xa6 := by
  sail_decode16 (0x8082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key off Crypto.HMACSHA256.RISCV64.key.image.size) 0xa6)

def hmacsha256keyDecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x24, 0x28, 0x2c, 0x30, 0x34, 0x38, 0x3c, 0x40, 0x44, 0x48, 0x4c, 0x50, 0x52, 0x54, 0x56, 0x5a, 0x5e, 0x62, 0x64, 0x66, 0x68, 0x6a, 0x6e, 0x72, 0x76, 0x78, 0x7a, 0x7c, 0x7e, 0x80, 0x82, 0x84, 0x86, 0x8a, 0x8c, 0x8e, 0x90, 0x92, 0x94, 0x96, 0x98, 0x9a, 0x9c, 0x9e, 0xa0, 0xa2, 0xa4, 0xa6]

theorem hmacsha256keyDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hmacsha256keyDecodeStarts0) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_10 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_12 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_14 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_16 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_18 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_1a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_1c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_1e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_20 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_24 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_28 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_2c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_30 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_34 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_38 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_3c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_40 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_44 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_48 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_4c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_50 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_52 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_54 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_56 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_5a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_5e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_62 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_64 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_66 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_68 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_6a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_6e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_72 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_76 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_78 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_7a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_7c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_7e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_80 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_82 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_84 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_86 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_8a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_8c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_8e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_90 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_92 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_94 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_96 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_98 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_9a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_9c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_9e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_a0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_a2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_a4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s) (agrees_a6 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
