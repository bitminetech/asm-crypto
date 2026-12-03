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

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xe4 := by
  sail_decode32 (0x1feb023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xe4)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xe8 := by
  sail_decode16 (0xf21#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xe8)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xea := by
  sail_decode16 (0xea1#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xea)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xec := by
  sail_decode16 (0x1361#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xec)

private theorem agrees_ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xee := by
  sail_decode16 (0xb7f5#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xee)

private theorem agrees_f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xf0 := by
  sail_decode32 (0x30a63#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xf0)

private theorem agrees_f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xf4 := by
  sail_decode32 (0xf4f83#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xf4)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xf8 := by
  sail_decode32 (0x1fe8023#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xf8)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xfc := by
  sail_decode16 (0xf05#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xfc)

private theorem agrees_fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0xfe := by
  sail_decode16 (0xe85#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0xfe)

private theorem agrees_100 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x100 := by
  sail_decode16 (0x137d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x100)

private theorem agrees_102 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x102 := by
  sail_decode16 (0xb7fd#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x102)

private theorem agrees_104 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x104 := by
  sail_decode32 (0x898513#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x104)

private theorem agrees_108 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x108 := by
  sail_decode16 (0x858a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x108)

private theorem agrees_10a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x10a := by
  sail_decode16 (0x8652#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x10a)

private theorem agrees_10c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x10c := by
  sail_decode32 (0x2d4000ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x10c)

private theorem agrees_110 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x110 := by
  sail_decode16 (0x4501#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x110)

private theorem agrees_112 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x112 := by
  sail_decode16 (0x6086#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x112)

private theorem agrees_114 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x114 := by
  sail_decode16 (0x6426#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x114)

private theorem agrees_116 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x116 := by
  sail_decode16 (0x64c6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x116)

private theorem agrees_118 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x118 := by
  sail_decode16 (0x6966#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x118)

private theorem agrees_11a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x11a := by
  sail_decode16 (0x7986#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x11a)

private theorem agrees_11c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x11c := by
  sail_decode16 (0x7a26#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x11c)

private theorem agrees_11e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x11e := by
  sail_decode16 (0x7ac6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x11e)

private theorem agrees_120 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x120 := by
  sail_decode16 (0x7b66#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x120)

private theorem agrees_122 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x122 := by
  sail_decode16 (0x6b8a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x122)

private theorem agrees_124 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x124 := by
  sail_decode16 (0x6c2a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x124)

private theorem agrees_126 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x126 := by
  sail_decode16 (0x6cca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x126)

private theorem agrees_128 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x128 := by
  sail_decode16 (0x6d6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x128)

private theorem agrees_12a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x12a := by
  sail_decode16 (0x7d8a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x12a)

private theorem agrees_12c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x12c := by
  sail_decode16 (0x614d#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x12c)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s 0x12e := by
  sail_decode16 (0x8082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry off Crypto.HMACSHA256.RISCV64.entry.image.size) 0x12e)

def hmacsha256entryDecodeStarts1 : List Nat := [0xe4, 0xe8, 0xea, 0xec, 0xee, 0xf0, 0xf4, 0xf8, 0xfc, 0xfe, 0x100, 0x102, 0x104, 0x108, 0x10a, 0x10c, 0x110, 0x112, 0x114, 0x116, 0x118, 0x11a, 0x11c, 0x11e, 0x120, 0x122, 0x124, 0x126, 0x128, 0x12a, 0x12c, 0x12e]

theorem hmacsha256entryDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hmacsha256entryDecodeStarts1) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_e4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_e8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_ea s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_ec s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_ee s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_f0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_f4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_f8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_fc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_fe s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_100 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_102 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_104 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_108 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_10a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_10c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_110 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_112 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_114 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_116 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_118 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_11a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_11c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_11e s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_120 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_122 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_124 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_126 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_128 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_12a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_12c s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s) (agrees_12e s profile) (
      (by simp)))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
