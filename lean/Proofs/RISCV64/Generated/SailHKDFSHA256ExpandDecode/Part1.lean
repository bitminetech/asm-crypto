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

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xd6 := by
  sail_decode32 (0x8098293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xd6)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xda := by
  sail_decode16 (0x92de#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xda)

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xdc := by
  sail_decode32 (0x1628023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xdc)

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xe0 := by
  sail_decode16 (0x4305#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xe0)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xe2 := by
  sail_decode32 (0x6b1d63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xe2)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xe6 := by
  sail_decode32 (0x3800293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xe6)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xea := by
  sail_decode32 (0x59b823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xea)

private theorem agrees_ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xee := by
  sail_decode32 (0x41b8293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xee)

private theorem agrees_f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xf2 := by
  sail_decode32 (0x59bc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xf2)

private theorem agrees_f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xf6 := by
  sail_decode32 (0x4098e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xf6)

private theorem agrees_fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xfa := by
  sail_decode16 (0xa035#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xfa)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xfc := by
  sail_decode16 (0x42e1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xfc)

private theorem agrees_fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xfe := by
  sail_decode32 (0x59b823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xfe)

private theorem agrees_102 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x102 := by
  sail_decode32 (0x61b8293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x102)

private theorem agrees_106 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x106 := by
  sail_decode32 (0x59bc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x106)

private theorem agrees_10a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x10a := by
  sail_decode16 (0x6286#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x10a)

private theorem agrees_10c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x10c := by
  sail_decode32 (0x659b023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x10c)

private theorem agrees_110 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x110 := by
  sail_decode16 (0x62a6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x110)

private theorem agrees_112 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x112 := by
  sail_decode32 (0x659b423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x112)

private theorem agrees_116 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x116 := by
  sail_decode16 (0x62c6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x116)

private theorem agrees_118 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x118 := by
  sail_decode32 (0x659b823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x118)

private theorem agrees_11c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x11c := by
  sail_decode16 (0x62e6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x11c)

private theorem agrees_11e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x11e := by
  sail_decode32 (0x659bc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x11e)

private theorem agrees_122 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x122 := by
  sail_decode32 (0x2098e93#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x122)

private theorem agrees_126 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x126 := by
  sail_decode16 (0x6f82#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x126)

private theorem agrees_128 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x128 := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x128)

private theorem agrees_12c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x12c := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x12c)

private theorem agrees_130 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x130 := by
  sail_decode16 (0x6fa2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x130)

private theorem agrees_132 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x132 := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x132)

private theorem agrees_136 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x136 := by
  sail_decode32 (0x1feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x136)

private theorem agrees_13a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x13a := by
  sail_decode16 (0x6fc2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x13a)

private theorem agrees_13c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x13c := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x13c)

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x140 := by
  sail_decode32 (0x1feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x140)

private theorem agrees_144 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x144 := by
  sail_decode16 (0x6fe2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x144)

private theorem agrees_146 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x146 := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x146)

private theorem agrees_14a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x14a := by
  sail_decode32 (0x1febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x14a)

private theorem agrees_14e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x14e := by
  sail_decode16 (0x7f82#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x14e)

private theorem agrees_150 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x150 := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x150)

private theorem agrees_154 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x154 := by
  sail_decode32 (0x3feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x154)

private theorem agrees_158 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x158 := by
  sail_decode16 (0x7fa2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x158)

private theorem agrees_15a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x15a := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x15a)

private theorem agrees_15e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x15e := by
  sail_decode32 (0x3feb423#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x15e)

private theorem agrees_162 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x162 := by
  sail_decode16 (0x7fc2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x162)

private theorem agrees_164 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x164 := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x164)

private theorem agrees_168 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x168 := by
  sail_decode32 (0x3feb823#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x168)

private theorem agrees_16c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x16c := by
  sail_decode16 (0x7fe2#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x16c)

private theorem agrees_16e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x16e := by
  sail_decode32 (0x1afcfb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x16e)

private theorem agrees_172 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x172 := by
  sail_decode32 (0x3febc23#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x172)

private theorem agrees_176 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x176 := by
  sail_decode32 (0x898513#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x176)

private theorem agrees_17a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x17a := by
  sail_decode16 (0x858a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x17a)

private theorem agrees_17c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x17c := by
  sail_decode16 (0x90#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x17c)

private theorem agrees_17e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x17e := by
  sail_decode32 (0x122000ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x17e)

private theorem agrees_182 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x182 := by
  sail_decode32 (0x418a8333#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x182)

private theorem agrees_186 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x186 := by
  sail_decode32 (0x2000293#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x186)

private theorem agrees_18a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x18a := by
  sail_decode32 (0x536363#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x18a)

private theorem agrees_18e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x18e := by
  sail_decode16 (0x8316#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x18e)

private theorem agrees_190 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x190 := by
  sail_decode32 (0x4010f13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x190)

private theorem agrees_194 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x194 := by
  sail_decode32 (0x18c8eb3#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x194)

private theorem agrees_198 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x198 := by
  sail_decode16 (0x4fa1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x198)

private theorem agrees_19a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x19a := by
  sail_decode32 (0x1f36a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x19a)

private theorem agrees_19e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x19e := by
  sail_decode32 (0xf3f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x19e)

private theorem agrees_1a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1a2 := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1a2)

private theorem agrees_1a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1a6 := by
  sail_decode16 (0xf21#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1a6)

private theorem agrees_1a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1a8 := by
  sail_decode16 (0xea1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1a8)

private theorem agrees_1aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1aa := by
  sail_decode16 (0x1361#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1aa)

private theorem agrees_1ac (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1ac := by
  sail_decode16 (0xb7f5#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1ac)

private theorem agrees_1ae (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1ae := by
  sail_decode32 (0x30a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1ae)

private theorem agrees_1b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1b2 := by
  sail_decode32 (0xf4f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1b2)

private theorem agrees_1b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1b6 := by
  sail_decode32 (0x1fe8023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1b6)

private theorem agrees_1ba (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1ba := by
  sail_decode16 (0xf05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1ba)

private theorem agrees_1bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1bc := by
  sail_decode16 (0xe85#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1bc)

private theorem agrees_1be (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1be := by
  sail_decode16 (0x137d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1be)

private theorem agrees_1c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c0 := by
  sail_decode16 (0xb7fd#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c0)

private theorem agrees_1c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c2 := by
  sail_decode32 (0x20c0c13#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c2)

private theorem agrees_1c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c6 := by
  sail_decode16 (0xb05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c6)

def hkdfsha256expandDecodeStarts1 : List Nat := [0xd6, 0xda, 0xdc, 0xe0, 0xe2, 0xe6, 0xea, 0xee, 0xf2, 0xf6, 0xfa, 0xfc, 0xfe, 0x102, 0x106, 0x10a, 0x10c, 0x110, 0x112, 0x116, 0x118, 0x11c, 0x11e, 0x122, 0x126, 0x128, 0x12c, 0x130, 0x132, 0x136, 0x13a, 0x13c, 0x140, 0x144, 0x146, 0x14a, 0x14e, 0x150, 0x154, 0x158, 0x15a, 0x15e, 0x162, 0x164, 0x168, 0x16c, 0x16e, 0x172, 0x176, 0x17a, 0x17c, 0x17e, 0x182, 0x186, 0x18a, 0x18e, 0x190, 0x194, 0x198, 0x19a, 0x19e, 0x1a2, 0x1a6, 0x1a8, 0x1aa, 0x1ac, 0x1ae, 0x1b2, 0x1b6, 0x1ba, 0x1bc, 0x1be, 0x1c0, 0x1c2, 0x1c6]

theorem hkdfsha256expandDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hkdfsha256expandDecodeStarts1) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_d6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_da s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_dc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_e0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_e2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_e6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_ea s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_ee s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_f2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_f6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_fa s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_fc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_fe s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_102 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_106 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_10a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_10c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_110 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_112 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_116 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_118 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_11c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_11e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_122 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_126 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_128 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_12c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_130 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_132 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_136 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_13a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_13c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_140 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_144 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_146 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_14a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_14e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_150 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_154 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_158 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_15a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_15e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_162 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_164 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_168 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_16c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_16e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_172 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_176 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_17a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_17c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_17e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_182 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_186 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_18a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_18e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_190 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_194 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_198 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_19a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_19e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1a2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1a6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1a8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1aa s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1ac s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1ae s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1b2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1b6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1ba s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1bc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1be s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1c0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1c2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1c6 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
