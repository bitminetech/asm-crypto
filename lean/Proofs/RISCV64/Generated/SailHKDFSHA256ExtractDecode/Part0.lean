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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0x0 := by
  sail_decode16 (0x1141#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0x0)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0x2 := by
  sail_decode16 (0xe006#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0x2)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0x4 := by
  sail_decode32 (0xecdff0ef#32) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0x4)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0x8 := by
  sail_decode16 (0x6082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0x8)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0xa := by
  sail_decode16 (0x141#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0xa)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s 0xc := by
  sail_decode16 (0x8082#16) in s under profile as hmacInstruction
    agrees ((fun off => Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HKDFSHA256.RISCV64.extract off Crypto.HKDFSHA256.RISCV64.extract.image.size) 0xc)

def hkdfsha256extractDecodeStarts0 : List Nat := [0x0, 0x2, 0x4, 0x8, 0xa, 0xc]

theorem hkdfsha256extractDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ hkdfsha256extractDecodeStarts0) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s off :=
  (agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_0 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_2 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_4 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_8 s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_a s profile) (
      agreeCons (P := (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s) (agrees_c s profile) (
      (by simp)))))))) off h

end Crypto.RISCV64.SailPort
