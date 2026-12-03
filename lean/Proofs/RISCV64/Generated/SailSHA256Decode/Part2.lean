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

private theorem agrees_200 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x200 := by
  sail_decode32 (0x16ac2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x200)

private theorem agrees_204 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x204 := by
  sail_decode32 (0x142f2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x204)

private theorem agrees_208 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x208 := by
  sail_decode32 (0x162c2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x208)

private theorem agrees_20c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x20c := by
  sail_decode32 (0x5b8bbb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x20c)

private theorem agrees_210 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x210 := by
  sail_decode32 (0x279313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x210)

private theorem agrees_214 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x214 := by
  sail_decode32 (0x6503b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x214)

private theorem agrees_218 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x218 := by
  sail_decode32 (0x3a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x218)

private theorem agrees_21c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x21c := by
  sail_decode32 (0x5b8bbb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x21c)

private theorem agrees_220 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x220 := by
  sail_decode32 (0x6103b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x220)

private theorem agrees_224 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x224 := by
  sail_decode32 (0x3a283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x224)

private theorem agrees_228 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x228 := by
  sail_decode32 (0x5b8bbb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x228)

private theorem agrees_22c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x22c := by
  sail_decode32 (0x17989bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x22c)

private theorem agrees_230 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x230 := by
  sail_decode32 (0x24529b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x230)

private theorem agrees_234 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x234 := by
  sail_decode32 (0x1e4131b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x234)

private theorem agrees_238 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x238 := by
  sail_decode32 (0x62e2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x238)

private theorem agrees_23c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x23c := by
  sail_decode32 (0xd4531b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x23c)

private theorem agrees_240 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x240 := by
  sail_decode32 (0x134139b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x240)

private theorem agrees_244 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x244 := by
  sail_decode32 (0x736333#32) in s under profile as shaInstruction
    agrees (decodeAt 0x244)

private theorem agrees_248 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x248 := by
  sail_decode32 (0x62c2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x248)

private theorem agrees_24c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x24c := by
  sail_decode32 (0x164531b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x24c)

private theorem agrees_250 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x250 := by
  sail_decode32 (0xa4139b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x250)

private theorem agrees_254 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x254 := by
  sail_decode32 (0x736333#32) in s under profile as shaInstruction
    agrees (decodeAt 0x254)

private theorem agrees_258 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x258 := by
  sail_decode32 (0x62c2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x258)

private theorem agrees_25c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x25c := by
  sail_decode32 (0x5b8bbb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x25c)

private theorem agrees_260 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x260 := by
  sail_decode32 (0x9462b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x260)

private theorem agrees_264 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x264 := by
  sail_decode32 (0x122f2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x264)

private theorem agrees_268 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x268 := by
  sail_decode32 (0x947333#32) in s under profile as shaInstruction
    agrees (decodeAt 0x268)

private theorem agrees_26c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x26c := by
  sail_decode32 (0x62e2b3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x26c)

private theorem agrees_270 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x270 := by
  sail_decode32 (0x5b8e3b#32) in s under profile as shaInstruction
    agrees (decodeAt 0x270)

private theorem agrees_274 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x274 := by
  sail_decode16 (0x8bda#16) in s under profile as shaInstruction
    agrees (decodeAt 0x274)

private theorem agrees_276 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x276 := by
  sail_decode16 (0x8b56#16) in s under profile as shaInstruction
    agrees (decodeAt 0x276)

private theorem agrees_278 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x278 := by
  sail_decode16 (0x8ad2#16) in s under profile as shaInstruction
    agrees (decodeAt 0x278)

private theorem agrees_27a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x27a := by
  sail_decode16 (0x8a4e#16) in s under profile as shaInstruction
    agrees (decodeAt 0x27a)

private theorem agrees_27c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x27c := by
  sail_decode16 (0x89ca#16) in s under profile as shaInstruction
    agrees (decodeAt 0x27c)

private theorem agrees_27e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x27e := by
  sail_decode16 (0x8926#16) in s under profile as shaInstruction
    agrees (decodeAt 0x27e)

private theorem agrees_280 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x280 := by
  sail_decode16 (0x84a2#16) in s under profile as shaInstruction
    agrees (decodeAt 0x280)

private theorem agrees_282 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x282 := by
  sail_decode16 (0x8472#16) in s under profile as shaInstruction
    agrees (decodeAt 0x282)

private theorem agrees_284 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x284 := by
  sail_decode16 (0x785#16) in s under profile as shaInstruction
    agrees (decodeAt 0x284)

private theorem agrees_286 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x286 := by
  sail_decode32 (0x4000293#32) in s under profile as shaInstruction
    agrees (decodeAt 0x286)

private theorem agrees_28a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x28a := by
  sail_decode32 (0xf457e3e3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x28a)

private theorem agrees_28e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x28e := by
  sail_decode32 (0x10012283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x28e)

private theorem agrees_292 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x292 := by
  sail_decode32 (0x8282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x292)

private theorem agrees_296 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x296 := by
  sail_decode32 (0x10512023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x296)

private theorem agrees_29a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x29a := by
  sail_decode32 (0x10412283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x29a)

private theorem agrees_29e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x29e := by
  sail_decode32 (0x9282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x29e)

private theorem agrees_2a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2a2 := by
  sail_decode32 (0x10512223#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2a2)

private theorem agrees_2a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2a6 := by
  sail_decode32 (0x10812283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2a6)

private theorem agrees_2aa (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2aa := by
  sail_decode32 (0x12282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2aa)

private theorem agrees_2ae (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ae := by
  sail_decode32 (0x10512423#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ae)

private theorem agrees_2b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2b2 := by
  sail_decode32 (0x10c12283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2b2)

private theorem agrees_2b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2b6 := by
  sail_decode32 (0x13282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2b6)

private theorem agrees_2ba (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ba := by
  sail_decode32 (0x10512623#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ba)

private theorem agrees_2be (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2be := by
  sail_decode32 (0x11012283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2be)

private theorem agrees_2c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2c2 := by
  sail_decode32 (0x14282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2c2)

private theorem agrees_2c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2c6 := by
  sail_decode32 (0x10512823#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2c6)

private theorem agrees_2ca (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ca := by
  sail_decode32 (0x11412283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ca)

private theorem agrees_2ce (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ce := by
  sail_decode32 (0x15282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ce)

private theorem agrees_2d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2d2 := by
  sail_decode32 (0x10512a23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2d2)

private theorem agrees_2d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2d6 := by
  sail_decode32 (0x11812283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2d6)

private theorem agrees_2da (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2da := by
  sail_decode32 (0x16282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2da)

private theorem agrees_2de (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2de := by
  sail_decode32 (0x10512c23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2de)

private theorem agrees_2e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2e2 := by
  sail_decode32 (0x11c12283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2e2)

private theorem agrees_2e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2e6 := by
  sail_decode32 (0x17282bb#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2e6)

private theorem agrees_2ea (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ea := by
  sail_decode32 (0x10512e23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ea)

private theorem agrees_2ee (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2ee := by
  sail_decode32 (0x4060613#32) in s under profile as shaInstruction
    agrees (decodeAt 0x2ee)

private theorem agrees_2f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2f2 := by
  sail_decode16 (0x16fd#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2f2)

private theorem agrees_2f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2f4 := by
  sail_decode16 (0xbbfd#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2f4)

private theorem agrees_2f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2f6 := by
  sail_decode16 (0xe709#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2f6)

private theorem agrees_2f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2f8 := by
  sail_decode16 (0x4705#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2f8)

private theorem agrees_2fa (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2fa := by
  sail_decode16 (0x1210#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2fa)

private theorem agrees_2fc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2fc := by
  sail_decode16 (0x86c2#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2fc)

private theorem agrees_2fe (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x2fe := by
  sail_decode16 (0xbbd5#16) in s under profile as shaInstruction
    agrees (decodeAt 0x2fe)

private theorem agrees_300 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x300 := by
  sail_decode32 (0x10012283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x300)

private theorem agrees_304 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x304 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x304)

private theorem agrees_308 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x308 := by
  sail_decode32 (0x658023#32) in s under profile as shaInstruction
    agrees (decodeAt 0x308)

def sha256DecodeStarts2 : List Nat := [0x200, 0x204, 0x208, 0x20c, 0x210, 0x214, 0x218, 0x21c, 0x220, 0x224, 0x228, 0x22c, 0x230, 0x234, 0x238, 0x23c, 0x240, 0x244, 0x248, 0x24c, 0x250, 0x254, 0x258, 0x25c, 0x260, 0x264, 0x268, 0x26c, 0x270, 0x274, 0x276, 0x278, 0x27a, 0x27c, 0x27e, 0x280, 0x282, 0x284, 0x286, 0x28a, 0x28e, 0x292, 0x296, 0x29a, 0x29e, 0x2a2, 0x2a6, 0x2aa, 0x2ae, 0x2b2, 0x2b6, 0x2ba, 0x2be, 0x2c2, 0x2c6, 0x2ca, 0x2ce, 0x2d2, 0x2d6, 0x2da, 0x2de, 0x2e2, 0x2e6, 0x2ea, 0x2ee, 0x2f2, 0x2f4, 0x2f6, 0x2f8, 0x2fa, 0x2fc, 0x2fe, 0x300, 0x304, 0x308]

theorem sha256DecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ sha256DecodeStarts2) : SHAImageDecodeAt s off :=
  (agreeCons (P := SHAImageDecodeAt s) (agrees_200 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_204 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_208 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_20c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_210 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_214 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_218 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_21c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_220 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_224 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_228 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_22c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_230 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_234 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_238 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_23c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_240 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_244 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_248 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_24c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_250 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_254 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_258 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_25c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_260 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_264 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_268 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_26c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_270 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_274 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_276 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_278 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_27a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_27c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_27e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_280 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_282 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_284 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_286 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_28a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_28e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_292 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_296 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_29a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_29e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2a2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2a6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2aa s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ae s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2b2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2b6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ba s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2be s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2c2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2c6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ca s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ce s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2d2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2d6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2da s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2de s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2e2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2e6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ea s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2ee s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2f2 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2f4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2f6 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2f8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2fa s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2fc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_2fe s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_300 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_304 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_308 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
