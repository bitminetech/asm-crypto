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

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xe6 := by
  sail_decode16 (0xee1a#16) in s under profile as shaInstruction
    agrees (decodeAt 0xe6)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xe8 := by
  sail_decode32 (0x517#32) in s under profile as shaInstruction
    agrees (decodeAt 0xe8)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xec := by
  sail_decode32 (0x33850513#32) in s under profile as shaInstruction
    agrees (decodeAt 0xec)

private theorem agrees_f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xf0 := by
  sail_decode16 (0x4701#16) in s under profile as shaInstruction
    agrees (decodeAt 0xf0)

private theorem agrees_f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xf2 := by
  sail_decode32 (0x20068263#32) in s under profile as shaInstruction
    agrees (decodeAt 0xf2)

private theorem agrees_f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xf6 := by
  sail_decode16 (0x4781#16) in s under profile as shaInstruction
    agrees (decodeAt 0xf6)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xf8 := by
  sail_decode32 (0x279313#32) in s under profile as shaInstruction
    agrees (decodeAt 0xf8)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0xfc := by
  sail_decode32 (0x6603b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0xfc)

private theorem agrees_100 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x100 := by
  sail_decode32 (0x3ce03#32) in s under profile as shaInstruction
    agrees (decodeAt 0x100)

private theorem agrees_104 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x104 := by
  sail_decode32 (0x13ce83#32) in s under profile as shaInstruction
    agrees (decodeAt 0x104)

private theorem agrees_108 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x108 := by
  sail_decode32 (0x23cf03#32) in s under profile as shaInstruction
    agrees (decodeAt 0x108)

private theorem agrees_10c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x10c := by
  sail_decode32 (0x33cf83#32) in s under profile as shaInstruction
    agrees (decodeAt 0x10c)

private theorem agrees_110 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x110 := by
  sail_decode32 (0x18e1e1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x110)

private theorem agrees_114 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x114 := by
  sail_decode16 (0xec2#16) in s under profile as shaInstruction
    agrees (decodeAt 0x114)

private theorem agrees_116 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x116 := by
  sail_decode16 (0xf22#16) in s under profile as shaInstruction
    agrees (decodeAt 0x116)

private theorem agrees_118 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x118 := by
  sail_decode32 (0x1de6e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x118)

private theorem agrees_11c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x11c := by
  sail_decode32 (0x1ee6e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x11c)

private theorem agrees_120 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x120 := by
  sail_decode32 (0x1fe6e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x120)

private theorem agrees_124 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x124 := by
  sail_decode32 (0x6103b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x124)

private theorem agrees_128 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x128 := by
  sail_decode32 (0x1c3a023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x128)

private theorem agrees_12c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x12c := by
  sail_decode16 (0x785#16) in s under profile as shaInstruction
    agrees (decodeAt 0x12c)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x12e := by
  sail_decode16 (0x42c1#16) in s under profile as shaInstruction
    agrees (decodeAt 0x12e)

private theorem agrees_130 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x130 := by
  sail_decode32 (0xfc57e4e3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x130)

private theorem agrees_134 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x134 := by
  sail_decode32 (0x279313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x134)

private theorem agrees_138 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x138 := by
  sail_decode32 (0x6103b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x138)

private theorem agrees_13c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x13c := by
  sail_decode32 (0xfc43a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x13c)

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x140 := by
  sail_decode32 (0x72de1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x140)

private theorem agrees_144 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x144 := by
  sail_decode32 (0x1929e9b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x144)

private theorem agrees_148 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x148 := by
  sail_decode32 (0x1de6e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x148)

private theorem agrees_14c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x14c := by
  sail_decode32 (0x122de9b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x14c)

private theorem agrees_150 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x150 := by
  sail_decode32 (0xe29f1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x150)

private theorem agrees_154 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x154 := by
  sail_decode32 (0x1eeeeb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x154)

private theorem agrees_158 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x158 := by
  sail_decode32 (0x1de4e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x158)

private theorem agrees_15c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x15c := by
  sail_decode32 (0x32de9b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x15c)

private theorem agrees_160 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x160 := by
  sail_decode32 (0x1de4e33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x160)

private theorem agrees_164 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x164 := by
  sail_decode32 (0xff83a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x164)

private theorem agrees_168 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x168 := by
  sail_decode32 (0x112de9b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x168)

private theorem agrees_16c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x16c := by
  sail_decode32 (0xf29f1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x16c)

private theorem agrees_170 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x170 := by
  sail_decode32 (0x1eeeeb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x170)

private theorem agrees_174 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x174 := by
  sail_decode32 (0x132df1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x174)

private theorem agrees_178 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x178 := by
  sail_decode32 (0xd29f9b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x178)

private theorem agrees_17c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x17c := by
  sail_decode32 (0x1ff6f33#32) in s under profile as shaInstruction
    agrees (decodeAt 0x17c)

private theorem agrees_180 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x180 := by
  sail_decode32 (0x1eeceb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x180)

private theorem agrees_184 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x184 := by
  sail_decode32 (0xa2df1b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x184)

private theorem agrees_188 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x188 := by
  sail_decode32 (0x1eeceb3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x188)

private theorem agrees_18c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x18c := by
  sail_decode32 (0xfc03a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x18c)

private theorem agrees_190 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x190 := by
  sail_decode32 (0x5e0e3b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x190)

private theorem agrees_194 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x194 := by
  sail_decode32 (0xfe43a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x194)

private theorem agrees_198 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x198 := by
  sail_decode32 (0x5e0e3b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x198)

private theorem agrees_19c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x19c := by
  sail_decode32 (0x1de0e3b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x19c)

private theorem agrees_1a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1a0 := by
  sail_decode32 (0x1c3a023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1a0)

private theorem agrees_1a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1a4 := by
  sail_decode16 (0x785#16) in s under profile as shaInstruction
    agrees (decodeAt 0x1a4)

private theorem agrees_1a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1a6 := by
  sail_decode32 (0x4000293#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1a6)

private theorem agrees_1aa (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1aa := by
  sail_decode32 (0xf857e5e3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1aa)

private theorem agrees_1ae (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1ae := by
  sail_decode32 (0x10012403#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1ae)

private theorem agrees_1b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1b2 := by
  sail_decode32 (0x10412483#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1b2)

private theorem agrees_1b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1b6 := by
  sail_decode32 (0x10812903#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1b6)

private theorem agrees_1ba (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1ba := by
  sail_decode32 (0x10c12983#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1ba)

private theorem agrees_1be (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1be := by
  sail_decode32 (0x11012a03#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1be)

private theorem agrees_1c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1c2 := by
  sail_decode32 (0x11412a83#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1c2)

private theorem agrees_1c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1c6 := by
  sail_decode32 (0x11812b03#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1c6)

private theorem agrees_1ca (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1ca := by
  sail_decode32 (0x11c12b83#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1ca)

private theorem agrees_1ce (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1ce := by
  sail_decode16 (0x4781#16) in s under profile as shaInstruction
    agrees (decodeAt 0x1ce)

private theorem agrees_1d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1d0 := by
  sail_decode32 (0x6a529b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1d0)

private theorem agrees_1d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1d4 := by
  sail_decode32 (0x1aa131b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1d4)

private theorem agrees_1d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1d8 := by
  sail_decode32 (0x62e2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1d8)

private theorem agrees_1dc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1dc := by
  sail_decode32 (0xba531b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1dc)

private theorem agrees_1e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1e0 := by
  sail_decode32 (0x15a139b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1e0)

private theorem agrees_1e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1e4 := by
  sail_decode32 (0x736333#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1e4)

private theorem agrees_1e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1e8 := by
  sail_decode32 (0x62c2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1e8)

private theorem agrees_1ec (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1ec := by
  sail_decode32 (0x19a531b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1ec)

private theorem agrees_1f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1f0 := by
  sail_decode32 (0x7a139b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1f0)

private theorem agrees_1f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1f4 := by
  sail_decode32 (0x736333#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1f4)

private theorem agrees_1f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1f8 := by
  sail_decode32 (0x62c2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1f8)

private theorem agrees_1fc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x1fc := by
  sail_decode32 (0x5b8bbb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x1fc)

def sha256DecodeStarts1 : List Nat := [0xe6, 0xe8, 0xec, 0xf0, 0xf2, 0xf6, 0xf8, 0xfc, 0x100, 0x104, 0x108, 0x10c, 0x110, 0x114, 0x116, 0x118, 0x11c, 0x120, 0x124, 0x128, 0x12c, 0x12e, 0x130, 0x134, 0x138, 0x13c, 0x140, 0x144, 0x148, 0x14c, 0x150, 0x154, 0x158, 0x15c, 0x160, 0x164, 0x168, 0x16c, 0x170, 0x174, 0x178, 0x17c, 0x180, 0x184, 0x188, 0x18c, 0x190, 0x194, 0x198, 0x19c, 0x1a0, 0x1a4, 0x1a6, 0x1aa, 0x1ae, 0x1b2, 0x1b6, 0x1ba, 0x1be, 0x1c2, 0x1c6, 0x1ca, 0x1ce, 0x1d0, 0x1d4, 0x1d8, 0x1dc, 0x1e0, 0x1e4, 0x1e8, 0x1ec, 0x1f0, 0x1f4, 0x1f8, 0x1fc]

theorem sha256DecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ sha256DecodeStarts1) : SHAImageDecodeAt s off :=
  (agreeCons (P := SHAImageDecodeAt s) (agrees_e6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_e8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_ec s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_f0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_f2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_f6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_f8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_fc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_100 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_104 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_108 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_10c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_110 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_114 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_116 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_118 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_11c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_120 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_124 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_128 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_12c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_12e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_130 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_134 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_138 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_13c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_140 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_144 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_148 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_14c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_150 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_154 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_158 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_15c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_160 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_164 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_168 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_16c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_170 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_174 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_178 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_17c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_180 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_184 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_188 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_18c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_190 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_194 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_198 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_19c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1a0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1a4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1a6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1aa s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1ae s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1b2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1b6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1ba s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1be s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1c2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1c6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1ca s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1ce s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1d0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1d4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1d8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1dc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1e0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1e4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1e8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1ec s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1f0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1f4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1f8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_1fc s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
