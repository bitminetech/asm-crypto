import Reference.AES128GCMAE
import Init.Data.ByteArray.Lemmas

namespace Crypto.Reference

def gcmEncryptedPayload (sealed : ByteArray) : ByteArray :=
  sealed.extract 0 (sealed.size - 16)

def gcmSuppliedTag (sealed : ByteArray) : ByteArray :=
  sealed.extract (sealed.size - 16) sealed.size

theorem gcmEncryptedPayload_size (sealed : ByteArray) :
    (gcmEncryptedPayload sealed).size = sealed.size - 16 := by
  have h : sealed.size - 16 ≤ sealed.size := Nat.sub_le _ _
  simp only [gcmEncryptedPayload, ByteArray.size_extract, Nat.min_eq_left h, Nat.sub_zero]

theorem gcmSuppliedTag_size (sealed : ByteArray) (h : 16 ≤ sealed.size) :
    (gcmSuppliedTag sealed).size = 16 := by
  simp only [gcmSuppliedTag, ByteArray.size_extract, Nat.min_self]
  omega

def gcmTagMatches (schedule : AES128Schedule) (iv : GcmIv)
    (sealed associated : ByteArray) : Prop :=
  (gcmSuppliedTag sealed).data =
    (gcmTag schedule iv associated (gcmEncryptedPayload sealed)).toArray

instance (schedule : AES128Schedule) (iv : GcmIv) (sealed associated : ByteArray) :
    Decidable (gcmTagMatches schedule iv sealed associated) :=
  inferInstanceAs (Decidable (_ = (_ : Array UInt8)))

def gcmAD (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (capacity : Nat) :
    Nat × Option ByteList :=
  if sealed.bytes.size < 16 then (3, none)
  else if capacity < 24 + (sealed.bytes.size - 16) then (1, none)
  else
    let schedule := aes128Expand key
    if gcmTagMatches schedule iv sealed.bytes associated.bytes then
      (0, some ⟨capacity, 24, gcmCiphertext schedule iv (gcmEncryptedPayload sealed.bytes)⟩)
    else (3, none)

theorem gcmAD_short (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (capacity : Nat)
    (short : sealed.bytes.size < 16) :
    gcmAD key iv sealed associated capacity = (3, none) := by
  simp only [gcmAD, if_pos short]

theorem gcmAD_small (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (capacity : Nat)
    (tagRoom : 16 ≤ sealed.bytes.size) (small : capacity < 24 + (sealed.bytes.size - 16)) :
    gcmAD key iv sealed associated capacity = (1, none) := by
  simp only [gcmAD, if_neg (Nat.not_lt.mpr tagRoom), if_pos small]

theorem gcmAD_wrongTag (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (capacity : Nat)
    (tagRoom : 16 ≤ sealed.bytes.size) (room : 24 + (sealed.bytes.size - 16) ≤ capacity)
    (wrong : ¬ gcmTagMatches (aes128Expand key) iv sealed.bytes associated.bytes) :
    gcmAD key iv sealed associated capacity = (3, none) := by
  simp only [gcmAD, if_neg (Nat.not_lt.mpr tagRoom), if_neg (Nat.not_lt.mpr room), if_neg wrong]

theorem gcmAD_accept (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (capacity : Nat)
    (tagRoom : 16 ≤ sealed.bytes.size) (room : 24 + (sealed.bytes.size - 16) ≤ capacity)
    (matched : gcmTagMatches (aes128Expand key) iv sealed.bytes associated.bytes) :
    let out : ByteList := ⟨capacity, 24, gcmCiphertext (aes128Expand key) iv (gcmEncryptedPayload sealed.bytes)⟩
    gcmAD key iv sealed associated capacity = (0, some out) ∧ out.WellFormed := by
  dsimp only
  refine ⟨by simp only [gcmAD, if_neg (Nat.not_lt.mpr tagRoom),
    if_neg (Nat.not_lt.mpr room), if_pos matched], ?_⟩
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ capacity ∧
    (gcmCiphertext (aes128Expand key) iv (gcmEncryptedPayload sealed.bytes)).size ≤ capacity - 24
  rw [gcmCiphertext_size, gcmEncryptedPayload_size]
  exact ⟨Nat.le_refl _, rfl, by omega, by omega⟩

theorem gcmAD_capacity_check (capacity count : Nat) :
    (24 ≤ capacity ∧ count ≤ capacity - 24) ↔ 24 + count ≤ capacity := by
  omega

end Crypto.Reference
