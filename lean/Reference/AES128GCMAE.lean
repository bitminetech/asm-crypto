import Reference.AES128CTR
import Reference.AES128GHASH

namespace Crypto.Reference

open EthLib.Base.ByteOrder (ofBE toBE)
open EthLib.Cryptography.Aes (Block cipher inc)

abbrev GcmIv := Vector UInt8 12

/-- The counter block for a 96-bit IV. -/
def gcmJ0 (iv : GcmIv) : Block := iv ++ (#v[0, 0, 0, 1] : Vector UInt8 4)

def gcmLengths (associated ciphertext : Nat) : Block :=
  toBE 8 (8 * associated) ++ toBE 8 (8 * ciphertext)

def gcmBlockValue (block : Block) : AES128GHASH.Block :=
  BitVec.ofNat 128 (ofBE block.toList)

def gcmCiphertext (schedule : AES128Schedule) (iv : GcmIv) (plaintext : ByteArray) : ByteArray :=
  aes128CtrXor schedule (inc 32 (gcmJ0 iv)) plaintext .low32

def gcmTag (schedule : AES128Schedule) (iv : GcmIv) (associated ciphertext : ByteArray) : Block :=
  let h := gcmBlockValue (cipher 10 schedule (toBE 16 0))
  let mask := gcmBlockValue (cipher 10 schedule (gcmJ0 iv))
  let a := AES128GHASH.ethUpdate 0 h associated
  let c := AES128GHASH.ethUpdate a h ciphertext
  let tag := AES128GHASH.mul (c ^^^ gcmBlockValue (gcmLengths associated.size ciphertext.size)) h ^^^ mask
  toBE 16 tag.toNat

def gcmSeal (key : AES128Key) (iv : GcmIv) (plaintext associated : ByteArray) : ByteArray :=
  let schedule := aes128Expand key
  let ciphertext := gcmCiphertext schedule iv plaintext
  ⟨ciphertext.data ++ (gcmTag schedule iv associated ciphertext).toArray⟩

def gcmRequired (plaintext : ByteList) : Nat := 24 + plaintext.bytes.size + 16

def gcmAE (key : AES128Key) (iv : GcmIv) (plaintext associated : ByteList) (capacity : Nat) :
    Nat × Option ByteList :=
  if capacity < gcmRequired plaintext then (1, none)
  else (0, some ⟨capacity, 24, gcmSeal key iv plaintext.bytes associated.bytes⟩)

theorem gcmCiphertext_size (schedule : AES128Schedule) (iv : GcmIv) (plaintext : ByteArray) :
    (gcmCiphertext schedule iv plaintext).size = plaintext.size :=
  aes128CtrXor_size schedule (inc 32 (gcmJ0 iv)) plaintext .low32

theorem gcmSeal_size (key : AES128Key) (iv : GcmIv) (plaintext associated : ByteArray) :
    (gcmSeal key iv plaintext associated).size = plaintext.size + 16 := by
  unfold gcmSeal
  simp only [ByteArray.size, Array.size_append, Vector.size_toArray]
  exact congrArg (· + 16) (gcmCiphertext_size (aes128Expand key) iv plaintext)

theorem gcmAE_reject (key : AES128Key) (iv : GcmIv) (plaintext associated : ByteList) (capacity : Nat)
    (small : capacity < gcmRequired plaintext) : gcmAE key iv plaintext associated capacity = (1, none) := by
  simp only [gcmAE, if_pos small]

theorem gcmAE_accept (key : AES128Key) (iv : GcmIv) (plaintext associated : ByteList) (capacity : Nat)
    (room : gcmRequired plaintext ≤ capacity) :
    let out : ByteList := ⟨capacity, 24, gcmSeal key iv plaintext.bytes associated.bytes⟩
    gcmAE key iv plaintext associated capacity = (0, some out) ∧ out.WellFormed := by
  dsimp only
  refine ⟨by simp only [gcmAE, if_neg (Nat.not_lt.mpr room)], ?_⟩
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ capacity ∧
    (gcmSeal key iv plaintext.bytes associated.bytes).size ≤ capacity - 24
  rw [gcmSeal_size]
  unfold gcmRequired at room
  exact ⟨Nat.le_refl _, rfl, by omega, by omega⟩

/-- The wrapper checks the subtraction before comparing the plaintext length. -/
theorem gcm_capacity_check (capacity count : Nat) :
    (40 ≤ capacity ∧ count ≤ capacity - 40) ↔ 24 + count + 16 ≤ capacity := by
  omega

end Crypto.Reference
