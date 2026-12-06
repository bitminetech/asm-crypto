import Proofs.Ed25519PublicKey.RISCV64PointFieldResult
import Proofs.Ed25519PublicKey.LiteralPool

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Ed25519.PublicKey (linkedBasePoint)

def basePointImage : List (BitVec 8) :=
  [0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
   0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
   0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
   0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
   0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xa3, 0xdd, 0xb7, 0xa5, 0xb3, 0x8a, 0xde, 0x6d, 0xf5, 0x52, 0x51, 0x77, 0x80, 0x9f, 0xf0, 0x20,
   0x7d, 0xe3, 0xab, 0x64, 0x8e, 0x4e, 0xea, 0x66, 0x65, 0x76, 0x8b, 0xd7, 0x0f, 0x5f, 0x87, 0x67]

def BasePointLoaded (s : CPU) (base : Addr) : Prop :=
  ∀ off < 128, s.mem.read8 (base + BitVec.ofNat 64 off) = basePointImage[off]!

private def imageWord (off : Nat) : BitVec 64 :=
  basePointImage[off + 7]! ++ basePointImage[off + 6]! ++ basePointImage[off + 5]! ++ basePointImage[off + 4]! ++
  basePointImage[off + 3]! ++ basePointImage[off + 2]! ++ basePointImage[off + 1]! ++ basePointImage[off + 0]!

private def imageField (off : Nat) : Words :=
  ⟨imageWord off, imageWord (off + 8), imageWord (off + 16), imageWord (off + 24)⟩

private theorem loadedWord (s : CPU) (base : Addr) (loaded : BasePointLoaded s base)
    (off : Nat) (fits : off + 8 ≤ 128) :
    s.mem.read64 (base + BitVec.ofNat 64 off) = imageWord off := by
  simp only [Arm64.Memory.read64, imageWord, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [loaded (off + 7) (by omega), loaded (off + 6) (by omega), loaded (off + 5) (by omega),
    loaded (off + 4) (by omega), loaded (off + 3) (by omega), loaded (off + 2) (by omega),
    loaded (off + 1) (by omega), loaded (off + 0) (by omega)]

private theorem loadedField (s : CPU) (base : Addr) (loaded : BasePointLoaded s base)
    (off : Nat) (fits : off + 32 ≤ 128) :
    fieldAt s (base + BitVec.ofNat 64 off) = (imageField off).bytes := by
  change (⟨s.mem.read64 (base + BitVec.ofNat 64 off),
    s.mem.read64 (base + BitVec.ofNat 64 off + 8#64),
    s.mem.read64 (base + BitVec.ofNat 64 off + 16#64),
    s.mem.read64 (base + BitVec.ofNat 64 off + 24#64)⟩ : Words).bytes = _
  simp only [BitVec.add_assoc, imageField]
  have w8 := loadedWord s base loaded (off + 8) (by omega)
  have w16 := loadedWord s base loaded (off + 16) (by omega)
  have w24 := loadedWord s base loaded (off + 24) (by omega)
  rw [BitVec.ofNat_add] at w8 w16 w24
  rw [loadedWord s base loaded off (by omega), w8, w16, w24]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem decodedBasePoint :
    (⟨(imageField 0).bytes, (imageField 32).bytes, (imageField 64).bytes, (imageField 96).bytes⟩ :
      Crypto.Ed25519.PublicKey.PointWords) = linkedBasePoint := by
  unfold linkedBasePoint
  congr 1

theorem basePointLoaded_words (s : CPU) (base : Addr) (loaded : BasePointLoaded s base) :
    pointAt s base = linkedBasePoint := by
  have zero := loadedField s base loaded 0 (by decide)
  change fieldAt s (base + 0#64) = _ at zero
  rw [BitVec.add_zero] at zero
  unfold pointAt
  rw [zero, loadedField s base loaded 32 (by decide), loadedField s base loaded 64 (by decide),
    loadedField s base loaded 96 (by decide)]
  exact decodedBasePoint

end Crypto.Ed25519.PublicKey.RISCV64
