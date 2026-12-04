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

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x30 := by
  sail_decode16 (0x1952#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x30)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x36 := by
  sail_decode16 (0x109#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x36)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x3e := by
  sail_decode16 (0x810#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x3e)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x42 := by
  sail_decode16 (0x1862#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x42)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x4a := by
  sail_decode16 (0x1972#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x4a)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x54 := by
  sail_decode16 (0x1662#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x54)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x5c := by
  sail_decode16 (0x1752#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x5c)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x64 := by
  sail_decode16 (0x18e0#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x64)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x68 := by
  sail_decode16 (0x89#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x68)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x6e := by
  sail_decode16 (0x809#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x6e)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x7e := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x7e)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x92 := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x92)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xa4 := by
  sail_decode16 (0x15a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xa4)

private theorem agrees_b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xb6 := by
  sail_decode16 (0x18a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xb6)

private theorem agrees_ba (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xba := by
  sail_decode16 (0xd8#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xba)

private theorem agrees_be (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xbe := by
  sail_decode16 (0x8d9d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xbe)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xc4 := by
  sail_decode16 (0xb1bd#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xc4)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xd4 := by
  sail_decode16 (0xf5c#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xd4)

private theorem agrees_d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xd8 := by
  sail_decode16 (0x809#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xd8)

private theorem agrees_de (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xde := by
  sail_decode16 (0x162#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xde)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xe8 := by
  sail_decode16 (0x380#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xe8)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0xf8 := by
  sail_decode16 (0x409#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0xf8)

private theorem agrees_10e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x10e := by
  sail_decode16 (0x659#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x10e)

private theorem agrees_114 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x114 := by
  sail_decode16 (0x659#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x114)

private theorem agrees_11a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x11a := by
  sail_decode16 (0x659#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x11a)

private theorem agrees_120 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x120 := by
  sail_decode16 (0x659#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x120)

private theorem agrees_124 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x124 := by
  sail_decode16 (0x209#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x124)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x12e := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x12e)

private theorem agrees_138 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x138 := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x138)

private theorem agrees_142 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x142 := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x142)

private theorem agrees_14c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x14c := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x14c)

private theorem agrees_156 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x156 := by
  sail_decode16 (0x3fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x156)

private theorem agrees_160 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x160 := by
  sail_decode16 (0x3fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x160)

private theorem agrees_16a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x16a := by
  sail_decode16 (0x3fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x16a)

private theorem agrees_174 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x174 := by
  sail_decode16 (0x3fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x174)

private theorem agrees_178 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x178 := by
  sail_decode16 (0x89#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x178)

private theorem agrees_180 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x180 := by
  sail_decode16 (0x1220#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x180)

private theorem agrees_188 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x188 := by
  sail_decode16 (0x200#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x188)

private theorem agrees_192 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x192 := by
  sail_decode16 (0x401#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x192)

private theorem agrees_196 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x196 := by
  sail_decode16 (0x18c#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x196)

private theorem agrees_1a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1a4 := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1a4)

private theorem agrees_1b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1b8 := by
  sail_decode16 (0x1fe#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1b8)

private theorem agrees_1c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c4 := by
  sail_decode16 (0x20c#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c4)

def expandExtraOffsets : List Nat := [0x30, 0x36, 0x3e, 0x42, 0x4a, 0x54, 0x5c, 0x64, 0x68, 0x6e, 0x7e, 0x92, 0xa4, 0xb6, 0xba, 0xbe, 0xc4, 0xd4, 0xd8, 0xde, 0xe8, 0xf8, 0x10e, 0x114, 0x11a, 0x120, 0x124, 0x12e, 0x138, 0x142, 0x14c, 0x156, 0x160, 0x16a, 0x174, 0x178, 0x180, 0x188, 0x192, 0x196, 0x1a4, 0x1b8, 0x1c4]

/-- Runtime decodes at additional halfwords accepted by the linked symbolic resolver. -/
theorem expandExtraDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ expandExtraOffsets) : HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand s off := by
  revert off
  unfold expandExtraOffsets
  apply agreeCons (agrees_30 s profile)
  apply agreeCons (agrees_36 s profile)
  apply agreeCons (agrees_3e s profile)
  apply agreeCons (agrees_42 s profile)
  apply agreeCons (agrees_4a s profile)
  apply agreeCons (agrees_54 s profile)
  apply agreeCons (agrees_5c s profile)
  apply agreeCons (agrees_64 s profile)
  apply agreeCons (agrees_68 s profile)
  apply agreeCons (agrees_6e s profile)
  apply agreeCons (agrees_7e s profile)
  apply agreeCons (agrees_92 s profile)
  apply agreeCons (agrees_a4 s profile)
  apply agreeCons (agrees_b6 s profile)
  apply agreeCons (agrees_ba s profile)
  apply agreeCons (agrees_be s profile)
  apply agreeCons (agrees_c4 s profile)
  apply agreeCons (agrees_d4 s profile)
  apply agreeCons (agrees_d8 s profile)
  apply agreeCons (agrees_de s profile)
  apply agreeCons (agrees_e8 s profile)
  apply agreeCons (agrees_f8 s profile)
  apply agreeCons (agrees_10e s profile)
  apply agreeCons (agrees_114 s profile)
  apply agreeCons (agrees_11a s profile)
  apply agreeCons (agrees_120 s profile)
  apply agreeCons (agrees_124 s profile)
  apply agreeCons (agrees_12e s profile)
  apply agreeCons (agrees_138 s profile)
  apply agreeCons (agrees_142 s profile)
  apply agreeCons (agrees_14c s profile)
  apply agreeCons (agrees_156 s profile)
  apply agreeCons (agrees_160 s profile)
  apply agreeCons (agrees_16a s profile)
  apply agreeCons (agrees_174 s profile)
  apply agreeCons (agrees_178 s profile)
  apply agreeCons (agrees_180 s profile)
  apply agreeCons (agrees_188 s profile)
  apply agreeCons (agrees_192 s profile)
  apply agreeCons (agrees_196 s profile)
  apply agreeCons (agrees_1a4 s profile)
  apply agreeCons (agrees_1b8 s profile)
  apply agreeCons (agrees_1c4 s profile)
  simp

end Crypto.RISCV64.SailPort
