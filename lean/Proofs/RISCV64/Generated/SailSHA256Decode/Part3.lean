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

private theorem agrees_30c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x30c := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x30c)

private theorem agrees_310 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x310 := by
  sail_decode32 (0x6580a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x310)

private theorem agrees_314 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x314 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x314)

private theorem agrees_318 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x318 := by
  sail_decode32 (0x658123#32) in s under profile as shaInstruction
    agrees (decodeAt 0x318)

private theorem agrees_31c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x31c := by
  sail_decode32 (0x5581a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x31c)

private theorem agrees_320 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x320 := by
  sail_decode32 (0x10412283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x320)

private theorem agrees_324 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x324 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x324)

private theorem agrees_328 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x328 := by
  sail_decode32 (0x658223#32) in s under profile as shaInstruction
    agrees (decodeAt 0x328)

private theorem agrees_32c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x32c := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x32c)

private theorem agrees_330 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x330 := by
  sail_decode32 (0x6582a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x330)

private theorem agrees_334 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x334 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x334)

private theorem agrees_338 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x338 := by
  sail_decode32 (0x658323#32) in s under profile as shaInstruction
    agrees (decodeAt 0x338)

private theorem agrees_33c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x33c := by
  sail_decode32 (0x5583a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x33c)

private theorem agrees_340 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x340 := by
  sail_decode32 (0x10812283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x340)

private theorem agrees_344 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x344 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x344)

private theorem agrees_348 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x348 := by
  sail_decode32 (0x658423#32) in s under profile as shaInstruction
    agrees (decodeAt 0x348)

private theorem agrees_34c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x34c := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x34c)

private theorem agrees_350 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x350 := by
  sail_decode32 (0x6584a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x350)

private theorem agrees_354 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x354 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x354)

private theorem agrees_358 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x358 := by
  sail_decode32 (0x658523#32) in s under profile as shaInstruction
    agrees (decodeAt 0x358)

private theorem agrees_35c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x35c := by
  sail_decode32 (0x5585a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x35c)

private theorem agrees_360 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x360 := by
  sail_decode32 (0x10c12283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x360)

private theorem agrees_364 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x364 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x364)

private theorem agrees_368 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x368 := by
  sail_decode32 (0x658623#32) in s under profile as shaInstruction
    agrees (decodeAt 0x368)

private theorem agrees_36c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x36c := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x36c)

private theorem agrees_370 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x370 := by
  sail_decode32 (0x6586a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x370)

private theorem agrees_374 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x374 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x374)

private theorem agrees_378 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x378 := by
  sail_decode32 (0x658723#32) in s under profile as shaInstruction
    agrees (decodeAt 0x378)

private theorem agrees_37c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x37c := by
  sail_decode32 (0x5587a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x37c)

private theorem agrees_380 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x380 := by
  sail_decode32 (0x11012283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x380)

private theorem agrees_384 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x384 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x384)

private theorem agrees_388 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x388 := by
  sail_decode32 (0x658823#32) in s under profile as shaInstruction
    agrees (decodeAt 0x388)

private theorem agrees_38c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x38c := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x38c)

private theorem agrees_390 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x390 := by
  sail_decode32 (0x6588a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x390)

private theorem agrees_394 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x394 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x394)

private theorem agrees_398 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x398 := by
  sail_decode32 (0x658923#32) in s under profile as shaInstruction
    agrees (decodeAt 0x398)

private theorem agrees_39c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x39c := by
  sail_decode32 (0x5589a3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x39c)

private theorem agrees_3a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3a0 := by
  sail_decode32 (0x11412283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3a0)

private theorem agrees_3a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3a4 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3a4)

private theorem agrees_3a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3a8 := by
  sail_decode32 (0x658a23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3a8)

private theorem agrees_3ac (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3ac := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3ac)

private theorem agrees_3b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3b0 := by
  sail_decode32 (0x658aa3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3b0)

private theorem agrees_3b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3b4 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3b4)

private theorem agrees_3b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3b8 := by
  sail_decode32 (0x658b23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3b8)

private theorem agrees_3bc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3bc := by
  sail_decode32 (0x558ba3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3bc)

private theorem agrees_3c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3c0 := by
  sail_decode32 (0x11812283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3c0)

private theorem agrees_3c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3c4 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3c4)

private theorem agrees_3c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3c8 := by
  sail_decode32 (0x658c23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3c8)

private theorem agrees_3cc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3cc := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3cc)

private theorem agrees_3d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3d0 := by
  sail_decode32 (0x658ca3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3d0)

private theorem agrees_3d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3d4 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3d4)

private theorem agrees_3d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3d8 := by
  sail_decode32 (0x658d23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3d8)

private theorem agrees_3dc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3dc := by
  sail_decode32 (0x558da3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3dc)

private theorem agrees_3e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3e0 := by
  sail_decode32 (0x11c12283#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3e0)

private theorem agrees_3e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3e4 := by
  sail_decode32 (0x182d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3e4)

private theorem agrees_3e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3e8 := by
  sail_decode32 (0x658e23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3e8)

private theorem agrees_3ec (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3ec := by
  sail_decode32 (0x102d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3ec)

private theorem agrees_3f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3f0 := by
  sail_decode32 (0x658ea3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3f0)

private theorem agrees_3f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3f4 := by
  sail_decode32 (0x82d313#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3f4)

private theorem agrees_3f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3f8 := by
  sail_decode32 (0x658f23#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3f8)

private theorem agrees_3fc (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x3fc := by
  sail_decode32 (0x558fa3#32) in s under profile as shaInstruction
    agrees (decodeAt 0x3fc)

private theorem agrees_400 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x400 := by
  sail_decode16 (0x4501#16) in s under profile as shaInstruction
    agrees (decodeAt 0x400)

private theorem agrees_402 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x402 := by
  sail_decode16 (0x741a#16) in s under profile as shaInstruction
    agrees (decodeAt 0x402)

private theorem agrees_404 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x404 := by
  sail_decode16 (0x74ba#16) in s under profile as shaInstruction
    agrees (decodeAt 0x404)

private theorem agrees_406 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x406 := by
  sail_decode16 (0x795a#16) in s under profile as shaInstruction
    agrees (decodeAt 0x406)

private theorem agrees_408 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x408 := by
  sail_decode16 (0x79fa#16) in s under profile as shaInstruction
    agrees (decodeAt 0x408)

private theorem agrees_40a (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x40a := by
  sail_decode16 (0x6a1e#16) in s under profile as shaInstruction
    agrees (decodeAt 0x40a)

private theorem agrees_40c (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x40c := by
  sail_decode16 (0x6abe#16) in s under profile as shaInstruction
    agrees (decodeAt 0x40c)

private theorem agrees_40e (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x40e := by
  sail_decode16 (0x6b5e#16) in s under profile as shaInstruction
    agrees (decodeAt 0x40e)

private theorem agrees_410 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x410 := by
  sail_decode16 (0x6bfe#16) in s under profile as shaInstruction
    agrees (decodeAt 0x410)

private theorem agrees_412 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x412 := by
  sail_decode16 (0x613d#16) in s under profile as shaInstruction
    agrees (decodeAt 0x412)

private theorem agrees_414 (s : RegisterMachine)
    (profile : DecodeProfile s) : SHAImageDecodeAt s 0x414 := by
  sail_decode16 (0x8082#16) in s under profile as shaInstruction
    agrees (decodeAt 0x414)

def sha256DecodeStarts3 : List Nat := [0x30c, 0x310, 0x314, 0x318, 0x31c, 0x320, 0x324, 0x328, 0x32c, 0x330, 0x334, 0x338, 0x33c, 0x340, 0x344, 0x348, 0x34c, 0x350, 0x354, 0x358, 0x35c, 0x360, 0x364, 0x368, 0x36c, 0x370, 0x374, 0x378, 0x37c, 0x380, 0x384, 0x388, 0x38c, 0x390, 0x394, 0x398, 0x39c, 0x3a0, 0x3a4, 0x3a8, 0x3ac, 0x3b0, 0x3b4, 0x3b8, 0x3bc, 0x3c0, 0x3c4, 0x3c8, 0x3cc, 0x3d0, 0x3d4, 0x3d8, 0x3dc, 0x3e0, 0x3e4, 0x3e8, 0x3ec, 0x3f0, 0x3f4, 0x3f8, 0x3fc, 0x400, 0x402, 0x404, 0x406, 0x408, 0x40a, 0x40c, 0x40e, 0x410, 0x412, 0x414]

theorem sha256DecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ sha256DecodeStarts3) : SHAImageDecodeAt s off :=
  (agreeCons (P := SHAImageDecodeAt s) (agrees_30c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_310 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_314 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_318 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_31c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_320 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_324 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_328 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_32c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_330 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_334 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_338 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_33c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_340 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_344 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_348 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_34c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_350 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_354 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_358 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_35c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_360 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_364 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_368 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_36c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_370 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_374 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_378 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_37c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_380 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_384 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_388 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_38c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_390 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_394 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_398 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_39c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3a0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3a4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3a8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3ac s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3b0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3b4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3b8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3bc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3c0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3c4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3c8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3cc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3d0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3d4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3d8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3dc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3e0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3e4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3e8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3ec s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3f0 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3f4 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3f8 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_3fc s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_400 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_402 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_404 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_406 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_408 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_40a s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_40c s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_40e s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_410 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_412 s profile) (
      agreeCons (P := SHAImageDecodeAt s) (agrees_414 s profile) (
      (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
