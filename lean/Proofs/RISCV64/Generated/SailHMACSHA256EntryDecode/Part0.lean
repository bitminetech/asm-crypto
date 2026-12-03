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
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x0 := by
  sail_decode16 (0x7171#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x2 := by
  sail_decode16 (0xe086#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x4 := by
  sail_decode16 (0xe4a2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x4)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x6 := by
  sail_decode16 (0xe8a6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x6)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x8 := by
  sail_decode16 (0xecca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xa := by
  sail_decode16 (0xf0ce#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xc := by
  sail_decode16 (0xf4d2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xc)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xe := by
  sail_decode16 (0xf8d6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xe)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x10 := by
  sail_decode16 (0xfcda#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x10)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x12 := by
  sail_decode16 (0xe15e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x12)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x14 := by
  sail_decode16 (0xe562#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x14)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x16 := by
  sail_decode16 (0xe966#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x16)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x18 := by
  sail_decode16 (0xed6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x18)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x1a := by
  sail_decode16 (0xf16e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x1a)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x1c := by
  sail_decode16 (0x84aa#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x1c)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x1e := by
  sail_decode16 (0x892e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x1e)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x20 := by
  sail_decode16 (0x89b2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x20)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x22 := by
  sail_decode16 (0x8a36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x22)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x24 := by
  sail_decode16 (0x4505#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x24)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x26 := by
  sail_decode32 (0x9b283#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x26)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x2a := by
  sail_decode32 (0x1093303#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x2a)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x2e := by
  sail_decode32 (0x6000393#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x2e)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x32 := by
  sail_decode32 (0xe72e063#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x32)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x36 := by
  sail_decode32 (0x407282b3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x36)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x3a := by
  sail_decode32 (0xc62ec63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x3a)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x3e := by
  sail_decode16 (0x8526#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x3e)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x40 := by
  sail_decode16 (0x858a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x40)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x42 := by
  sail_decode32 (0x2ee000ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x42)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x46 := by
  sail_decode32 (0x9b283#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x46)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x4a := by
  sail_decode16 (0x12e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x4a)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x4c := by
  sail_decode32 (0x59b423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x4c)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x50 := by
  sail_decode16 (0x42e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x50)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x52 := by
  sail_decode32 (0x59b823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x52)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x56 := by
  sail_decode32 (0x1093303#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x56)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x5a := by
  sail_decode32 (0x4030293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x5a)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x5e := by
  sail_decode32 (0x59bc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x5e)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x62 := by
  sail_decode32 (0xd8ee37#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x62)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x66 := by
  sail_decode32 (0x8d9e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x66)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x6a := by
  sail_decode16 (0xe36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x6a)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x6c := by
  sail_decode32 (0xb1be0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x6c)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x70 := by
  sail_decode16 (0xe36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x70)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x72 := by
  sail_decode32 (0x363e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x72)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x76 := by
  sail_decode16 (0xe32#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x76)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x78 := by
  sail_decode32 (0x636e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x78)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x7c := by
  sail_decode32 (0x2098e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x7c)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x80 := by
  sail_decode16 (0x6f82#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x80)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x82 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x82)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x86 := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x86)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x8a := by
  sail_decode16 (0x6fa2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x8a)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x8c := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x8c)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x90 := by
  sail_decode32 (0x1feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x90)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x94 := by
  sail_decode16 (0x6fc2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x94)

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x96 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x96)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x9a := by
  sail_decode32 (0x1feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x9a)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x9e := by
  sail_decode16 (0x6fe2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x9e)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xa0 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xa0)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xa4 := by
  sail_decode32 (0x1febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xa4)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xa8 := by
  sail_decode16 (0x7f82#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xa8)

private theorem agrees_aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xaa := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xaa)

private theorem agrees_ae (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xae := by
  sail_decode32 (0x3feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xae)

private theorem agrees_b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xb2 := by
  sail_decode16 (0x7fa2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xb2)

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xb4 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xb4)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xb8 := by
  sail_decode32 (0x3feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xb8)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xbc := by
  sail_decode16 (0x7fc2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xbc)

private theorem agrees_be (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xbe := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xbe)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xc2 := by
  sail_decode32 (0x3feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xc2)

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xc6 := by
  sail_decode16 (0x7fe2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xc6)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xc8 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xc8)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xcc := by
  sail_decode32 (0x3febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xcc)

private theorem agrees_d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xd0 := by
  sail_decode32 (0x893f03#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xd0)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xd4 := by
  sail_decode16 (0x9f4a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xd4)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xd6 := by
  sail_decode32 (0x6098e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xd6)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xda := by
  sail_decode16 (0x4fa1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xda)

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xdc := by
  sail_decode32 (0x1f36a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xdc)

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xe0 := by
  sail_decode32 (0xf3f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xe0)

def hmacsha256entryDecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x2a, 0x2e, 0x32, 0x36, 0x3a, 0x3e, 0x40, 0x42, 0x46, 0x4a, 0x4c, 0x50, 0x52, 0x56, 0x5a, 0x5e, 0x62, 0x66, 0x6a, 0x6c, 0x70, 0x72, 0x76, 0x78, 0x7c, 0x80, 0x82, 0x86, 0x8a, 0x8c, 0x90, 0x94, 0x96, 0x9a, 0x9e, 0xa0, 0xa4, 0xa8, 0xaa, 0xae, 0xb2, 0xb4, 0xb8, 0xbc, 0xbe, 0xc2, 0xc6, 0xc8, 0xcc, 0xd0, 0xd4, 0xd6, 0xda, 0xdc, 0xe0]

theorem hmacsha256entryDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hmacsha256entryDecodeStarts0) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_10 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_12 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_14 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_16 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_18 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_1a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_1c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_1e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_20 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_22 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_24 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_26 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_2a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_2e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_32 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_36 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_3a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_3e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_40 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_42 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_46 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_4a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_4c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_50 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_52 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_56 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_5a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_5e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_62 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_66 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_6a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_6c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_70 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_72 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_76 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_78 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_7c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_80 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_82 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_86 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_8a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_8c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_90 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_94 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_96 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_9a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_9e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_a0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_a4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_a8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_aa s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_ae s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_b2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_b4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_b8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_bc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_be s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_c2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_c6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_c8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_cc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_d0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_d4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_d6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_da s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_dc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_e0 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
