import Models.RISCV64SailDecodeProof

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
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x0 := by
  sail_decode16 (0x7105#16) in s under profile as shaInstruction
    agrees (decodeAt 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2 := by
  sail_decode16 (0xf322#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x4 := by
  sail_decode16 (0xf726#16) in s under profile as shaInstruction
    agrees (decodeAt 0x4)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x6 := by
  sail_decode16 (0xfb4a#16) in s under profile as shaInstruction
    agrees (decodeAt 0x6)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x8 := by
  sail_decode16 (0xff4e#16) in s under profile as shaInstruction
    agrees (decodeAt 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xa := by
  sail_decode16 (0xe3d2#16) in s under profile as shaInstruction
    agrees (decodeAt 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xc := by
  sail_decode16 (0xe7d6#16) in s under profile as shaInstruction
    agrees (decodeAt 0xc)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xe := by
  sail_decode16 (0xebda#16) in s under profile as shaInstruction
    agrees (decodeAt 0xe)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x10 := by
  sail_decode16 (0xefde#16) in s under profile as shaInstruction
    agrees (decodeAt 0x10)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x12 := by
  sail_decode32 (0x853283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x12)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x16 := by
  sail_decode32 (0x1053303#32) in s under profile as shaInstruction
    agrees (decodeAt 0x16)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1a := by
  sail_decode32 (0x550633#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1a)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1e := by
  sail_decode16 (0xf202#16) in s under profile as shaInstruction
    agrees (decodeAt 0x1e)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x20 := by
  sail_decode16 (0xf602#16) in s under profile as shaInstruction
    agrees (decodeAt 0x20)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x22 := by
  sail_decode16 (0xfa02#16) in s under profile as shaInstruction
    agrees (decodeAt 0x22)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x24 := by
  sail_decode16 (0xfe02#16) in s under profile as shaInstruction
    agrees (decodeAt 0x24)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x26 := by
  sail_decode16 (0xe282#16) in s under profile as shaInstruction
    agrees (decodeAt 0x26)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x28 := by
  sail_decode16 (0xe682#16) in s under profile as shaInstruction
    agrees (decodeAt 0x28)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2a := by
  sail_decode16 (0xea82#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2a)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2c := by
  sail_decode16 (0xee82#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2c)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2e := by
  sail_decode16 (0xf282#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2e)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x30 := by
  sail_decode16 (0xf682#16) in s under profile as shaInstruction
    agrees (decodeAt 0x30)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x32 := by
  sail_decode16 (0xfa82#16) in s under profile as shaInstruction
    agrees (decodeAt 0x32)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x34 := by
  sail_decode16 (0xfe82#16) in s under profile as shaInstruction
    agrees (decodeAt 0x34)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x36 := by
  sail_decode16 (0xe302#16) in s under profile as shaInstruction
    agrees (decodeAt 0x36)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x38 := by
  sail_decode16 (0xe702#16) in s under profile as shaInstruction
    agrees (decodeAt 0x38)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3a := by
  sail_decode16 (0xeb02#16) in s under profile as shaInstruction
    agrees (decodeAt 0x3a)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3c := by
  sail_decode16 (0xef02#16) in s under profile as shaInstruction
    agrees (decodeAt 0x3c)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3e := by
  sail_decode32 (0x3f37393#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3e)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x42 := by
  sail_decode32 (0x635693#32) in s under profile as shaInstruction
    agrees (decodeAt 0x42)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x46 := by
  sail_decode32 (0x669e13#32) in s under profile as shaInstruction
    agrees (decodeAt 0x46)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x4a := by
  sail_decode16 (0x9e32#16) in s under profile as shaInstruction
    agrees (decodeAt 0x4a)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x4c := by
  sail_decode32 (0x12010e93#32) in s under profile as shaInstruction
    agrees (decodeAt 0x4c)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x50 := by
  sail_decode16 (0x4f01#16) in s under profile as shaInstruction
    agrees (decodeAt 0x50)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x52 := by
  sail_decode32 (0x7f7c63#32) in s under profile as shaInstruction
    agrees (decodeAt 0x52)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x56 := by
  sail_decode32 (0x1ee0fb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x56)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x5a := by
  sail_decode32 (0xfc283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x5a)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x5e := by
  sail_decode32 (0x1ee8fb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x5e)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x62 := by
  sail_decode32 (0x5f8023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x62)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x66 := by
  sail_decode16 (0xf05#16) in s under profile as shaInstruction
    agrees (decodeAt 0x66)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x68 := by
  sail_decode16 (0xb7ed#16) in s under profile as shaInstruction
    agrees (decodeAt 0x68)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x6a := by
  sail_decode32 (0x7e8fb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x6a)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x6e := by
  sail_decode32 (0x8000293#32) in s under profile as shaInstruction
    agrees (decodeAt 0x6e)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x72 := by
  sail_decode32 (0x5f8023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x72)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x76 := by
  sail_decode16 (0x4805#16) in s under profile as shaInstruction
    agrees (decodeAt 0x76)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x78 := by
  sail_decode32 (0x3800293#32) in s under profile as shaInstruction
    agrees (decodeAt 0x78)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x7c := by
  sail_decode32 (0x53e363#32) in s under profile as shaInstruction
    agrees (decodeAt 0x7c)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x80 := by
  sail_decode16 (0x4809#16) in s under profile as shaInstruction
    agrees (decodeAt 0x80)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x82 := by
  sail_decode32 (0x331293#32) in s under profile as shaInstruction
    agrees (decodeAt 0x82)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x86 := by
  sail_decode32 (0x681f13#32) in s under profile as shaInstruction
    agrees (decodeAt 0x86)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x8a := by
  sail_decode16 (0x9f76#16) in s under profile as shaInstruction
    agrees (decodeAt 0x8a)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x8c := by
  sail_decode32 (0x382df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0x8c)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x90 := by
  sail_decode32 (0xffff0c23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x90)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x94 := by
  sail_decode32 (0x302df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0x94)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x98 := by
  sail_decode32 (0xffff0ca3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x98)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x9c := by
  sail_decode32 (0x282df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0x9c)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xa0 := by
  sail_decode32 (0xffff0d23#32) in s under profile as shaInstruction
    agrees (decodeAt 0xa0)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xa4 := by
  sail_decode32 (0x202df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0xa4)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xa8 := by
  sail_decode32 (0xffff0da3#32) in s under profile as shaInstruction
    agrees (decodeAt 0xa8)

private theorem agrees_ac (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xac := by
  sail_decode32 (0x182df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0xac)

private theorem agrees_b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xb0 := by
  sail_decode32 (0xffff0e23#32) in s under profile as shaInstruction
    agrees (decodeAt 0xb0)

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xb4 := by
  sail_decode32 (0x102df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0xb4)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xb8 := by
  sail_decode32 (0xffff0ea3#32) in s under profile as shaInstruction
    agrees (decodeAt 0xb8)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xbc := by
  sail_decode32 (0x82df93#32) in s under profile as shaInstruction
    agrees (decodeAt 0xbc)

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xc0 := by
  sail_decode32 (0xffff0f23#32) in s under profile as shaInstruction
    agrees (decodeAt 0xc0)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xc4 := by
  sail_decode32 (0xfe5f0fa3#32) in s under profile as shaInstruction
    agrees (decodeAt 0xc4)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xc8 := by
  sail_decode32 (0x297#32) in s under profile as shaInstruction
    agrees (decodeAt 0xc8)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xcc := by
  sail_decode32 (0x45828293#32) in s under profile as shaInstruction
    agrees (decodeAt 0xcc)

private theorem agrees_d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xd0 := by
  sail_decode32 (0x2b303#32) in s under profile as shaInstruction
    agrees (decodeAt 0xd0)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xd4 := by
  sail_decode16 (0xe21a#16) in s under profile as shaInstruction
    agrees (decodeAt 0xd4)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xd6 := by
  sail_decode32 (0x82b303#32) in s under profile as shaInstruction
    agrees (decodeAt 0xd6)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xda := by
  sail_decode16 (0xe61a#16) in s under profile as shaInstruction
    agrees (decodeAt 0xda)

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xdc := by
  sail_decode32 (0x102b303#32) in s under profile as shaInstruction
    agrees (decodeAt 0xdc)

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xe0 := by
  sail_decode16 (0xea1a#16) in s under profile as shaInstruction
    agrees (decodeAt 0xe0)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xe2 := by
  sail_decode32 (0x182b303#32) in s under profile as shaInstruction
    agrees (decodeAt 0xe2)

def sha256DecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe, 0x10, 0x12, 0x16, 0x1a, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x32, 0x34, 0x36, 0x38, 0x3a, 0x3c, 0x3e, 0x42, 0x46, 0x4a, 0x4c, 0x50, 0x52, 0x56, 0x5a, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x72, 0x76, 0x78, 0x7c, 0x80, 0x82, 0x86, 0x8a, 0x8c, 0x90, 0x94, 0x98, 0x9c, 0xa0, 0xa4, 0xa8, 0xac, 0xb0, 0xb4, 0xb8, 0xbc, 0xc0, 0xc4, 0xc8, 0xcc, 0xd0, 0xd4, 0xd6, 0xda, 0xdc, 0xe0, 0xe2]

theorem sha256DecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ sha256DecodeStarts0) : SHAImageDecodeAt s off :=
  (agreeCons (P := SHAImageDecodeAt s) (agrees_0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_10 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_12 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_16 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_20 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_22 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_24 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_26 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_28 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_30 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_32 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_34 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_36 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_38 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_42 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_46 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_4a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_4c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_50 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_52 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_56 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_5a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_5e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_62 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_66 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_68 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_6a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_6e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_72 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_76 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_78 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_7c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_80 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_82 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_86 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_8a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_8c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_90 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_94 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_98 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_9c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_a0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_a4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_a8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_ac s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_b0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_b4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_b8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_bc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_c0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_c4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_c8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_cc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_d0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_d4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_d6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_da s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_dc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_e0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_e2 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
