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
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x0 := by
  sail_decode16 (0x7151#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x2 := by
  sail_decode16 (0xe106#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x4 := by
  sail_decode16 (0xe522#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x4)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x6 := by
  sail_decode16 (0xe926#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x6)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x8 := by
  sail_decode16 (0xed4a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xa := by
  sail_decode16 (0xf14e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc := by
  sail_decode16 (0xf552#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xe := by
  sail_decode16 (0xf956#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xe)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x10 := by
  sail_decode16 (0xfd5a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x10)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x12 := by
  sail_decode16 (0xe1de#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x12)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x14 := by
  sail_decode16 (0xe5e2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x14)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x16 := by
  sail_decode16 (0xe9e6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x16)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x18 := by
  sail_decode16 (0xedea#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x18)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x1a := by
  sail_decode16 (0xf1ee#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x1a)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x1c := by
  sail_decode16 (0x84ae#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x1c)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x1e := by
  sail_decode16 (0x8932#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x1e)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x20 := by
  sail_decode16 (0x8ac#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x20)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x22 := by
  sail_decode32 (0x89eff0ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x22)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x26 := by
  sail_decode32 (0x7800293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x26)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x2a := by
  sail_decode16 (0xe016#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x2a)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x2c := by
  sail_decode16 (0x42e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x2c)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x2e := by
  sail_decode16 (0xe416#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x2e)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x30 := by
  sail_decode32 (0x6000293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x30)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x34 := by
  sail_decode16 (0xe816#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x34)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x36 := by
  sail_decode32 (0x1717e37#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x36)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x3a := by
  sail_decode32 (0x171e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x3a)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x3e := by
  sail_decode16 (0xe32#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x3e)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x40 := by
  sail_decode32 (0x717e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x40)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x44 := by
  sail_decode16 (0xe36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x44)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x46 := by
  sail_decode32 (0x2e3e0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x46)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x4a := by
  sail_decode16 (0xe36#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x4a)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x4c := by
  sail_decode32 (0xc5ce0e13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x4c)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x50 := by
  sail_decode32 (0x1810e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x50)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x54 := by
  sail_decode32 (0x4bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x54)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x58 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x58)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x5c := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x5c)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x60 := by
  sail_decode32 (0x84bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x60)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x64 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x64)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x68 := by
  sail_decode32 (0x1feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x68)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x6c := by
  sail_decode32 (0x104bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x6c)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x70 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x70)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x74 := by
  sail_decode32 (0x1feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x74)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x78 := by
  sail_decode32 (0x184bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x78)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x7c := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x7c)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x80 := by
  sail_decode32 (0x1febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x80)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x84 := by
  sail_decode32 (0x204bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x84)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x88 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x88)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x8c := by
  sail_decode32 (0x3feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x8c)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x90 := by
  sail_decode32 (0x284bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x90)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x94 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x94)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x98 := by
  sail_decode32 (0x3feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x98)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0x9c := by
  sail_decode32 (0x304bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0x9c)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xa0 := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xa0)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xa4 := by
  sail_decode32 (0x3feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xa4)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xa8 := by
  sail_decode32 (0x384bf83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xa8)

private theorem agrees_ac (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xac := by
  sail_decode32 (0x1cfcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xac)

private theorem agrees_b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xb0 := by
  sail_decode32 (0x3febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xb0)

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xb4 := by
  sail_decode16 (0x850a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xb4)

private theorem agrees_b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xb6 := by
  sail_decode16 (0x85ca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xb6)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xb8 := by
  sail_decode32 (0x808ff0ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xb8)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xbc := by
  sail_decode16 (0x608a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xbc)

private theorem agrees_be (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xbe := by
  sail_decode16 (0x642a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xbe)

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc0 := by
  sail_decode16 (0x64ca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc0)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc2 := by
  sail_decode16 (0x696a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc2)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc4 := by
  sail_decode16 (0x798a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc4)

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc6 := by
  sail_decode16 (0x7a2a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc6)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xc8 := by
  sail_decode16 (0x7aca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xc8)

private theorem agrees_ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xca := by
  sail_decode16 (0x7b6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xca)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xcc := by
  sail_decode16 (0x6b8e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xcc)

private theorem agrees_ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xce := by
  sail_decode16 (0x6c2e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xce)

private theorem agrees_d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xd0 := by
  sail_decode16 (0x6cce#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xd0)

private theorem agrees_d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xd2 := by
  sail_decode16 (0x6d6e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xd2)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xd4 := by
  sail_decode16 (0x7d8e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xd4)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xd6 := by
  sail_decode16 (0x616d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xd6)

private theorem agrees_d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s 0xd8 := by
  sail_decode16 (0x8082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish off Crypto.HMACSHA256.RISCV64.finish.image.size) 0xd8)

def hmacsha256finishDecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x26, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x3a, 0x3e, 0x40, 0x44, 0x46, 0x4a, 0x4c, 0x50, 0x54, 0x58, 0x5c, 0x60, 0x64, 0x68, 0x6c, 0x70, 0x74, 0x78, 0x7c, 0x80, 0x84, 0x88, 0x8c, 0x90, 0x94, 0x98, 0x9c, 0xa0, 0xa4, 0xa8, 0xac, 0xb0, 0xb4, 0xb6, 0xb8, 0xbc, 0xbe, 0xc0, 0xc2, 0xc4, 0xc6, 0xc8, 0xca, 0xcc, 0xce, 0xd0, 0xd2, 0xd4, 0xd6, 0xd8]

theorem hmacsha256finishDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hmacsha256finishDecodeStarts0) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_10 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_12 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_14 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_16 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_18 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_1a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_1c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_1e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_20 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_22 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_26 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_2a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_2c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_2e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_30 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_34 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_36 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_3a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_3e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_40 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_44 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_46 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_4a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_4c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_50 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_54 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_58 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_5c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_60 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_64 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_68 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_6c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_70 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_74 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_78 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_7c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_80 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_84 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_88 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_8c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_90 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_94 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_98 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_9c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_a0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_a4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_a8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_ac s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_b0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_b4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_b6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_b8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_bc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_be s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_c8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_ca s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_cc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_ce s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_d0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_d2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_d4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_d6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s) (agrees_d8 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
