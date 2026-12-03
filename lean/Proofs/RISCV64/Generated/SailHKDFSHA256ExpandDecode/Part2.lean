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

private theorem agrees_1c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1c8 := by
  sail_decode16 (0xb729#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1c8)

private theorem agrees_1ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1ca := by
  sail_decode16 (0x4501#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1ca)

private theorem agrees_1cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1cc := by
  sail_decode16 (0x7086#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1cc)

private theorem agrees_1ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1ce := by
  sail_decode16 (0x7426#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1ce)

private theorem agrees_1d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1d0 := by
  sail_decode16 (0x74c6#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1d0)

private theorem agrees_1d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1d2 := by
  sail_decode16 (0x7966#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1d2)

private theorem agrees_1d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1d4 := by
  sail_decode16 (0x698a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1d4)

private theorem agrees_1d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1d6 := by
  sail_decode16 (0x6a2a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1d6)

private theorem agrees_1d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1d8 := by
  sail_decode16 (0x6aca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1d8)

private theorem agrees_1da (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1da := by
  sail_decode16 (0x6b6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1da)

private theorem agrees_1dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1dc := by
  sail_decode16 (0x7b8a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1dc)

private theorem agrees_1de (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1de := by
  sail_decode16 (0x7c2a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1de)

private theorem agrees_1e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e0 := by
  sail_decode16 (0x7cca#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e0)

private theorem agrees_1e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e2 := by
  sail_decode16 (0x7d6a#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e2)

private theorem agrees_1e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e4 := by
  sail_decode16 (0x6d8e#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e4)

private theorem agrees_1e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e6 := by
  sail_decode16 (0x6169#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e6)

private theorem agrees_1e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s 0x1e8 := by
  sail_decode16 (0x8082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.expand off Crypto.HKDFSHA256.RISCV64.expand.image.size) 0x1e8)

def hkdfsha256expandDecodeStarts2 : List Nat := [0x1c8, 0x1ca, 0x1cc, 0x1ce, 0x1d0, 0x1d2, 0x1d4, 0x1d6, 0x1d8, 0x1da, 0x1dc, 0x1de, 0x1e0, 0x1e2, 0x1e4, 0x1e6, 0x1e8]

theorem hkdfsha256expandDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hkdfsha256expandDecodeStarts2) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1c8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1ca s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1cc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1ce s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1d0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1d2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1d4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1d6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1d8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1da s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1dc s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1de s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e6 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s) (agrees_1e8 s profile) (
      (by simp))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
