import Proofs.KzgFk20.Request
set_option autoImplicit false
namespace Crypto.Kzg.Fk20

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.HMACSHA256 (regionSlice)

abbrev word (n : Nat) := BitVec.ofNat 64 n
variable {e : Nat}

theorem word_next (e : Nat) : word e + 1#64 = word (e+1) := by
  rw [word,word,BitVec.ofNat_add]

theorem word_prev (e : Nat) : word (e+1) - 1#64 = word e := by
  rw [← word_next,BitVec.add_sub_cancel]

theorem shift_offset (e : Nat) : word (e+1) <<< 11 = word (32 * start e) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,start,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem shift_width (he : e < 63) : 4096#64 - (word (e+1) <<< 6) = word (width e) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,width,start,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem shift_size (e : Nat) :
    37160#64 + (word (width e) <<< 5) = word (G1Lincomb.required (width e)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [G1Lincomb.required,word,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  have : width e ≤ 4096 := Nat.sub_le _ _
  omega

theorem point_offset (r : Request) (i : Nat) :
    r.points.base + word i * 144#64 = (pointSlot r.points i).base := by
  rw [BitVec.mul_comm,pointSlot,regionSlice,BitVec.ofNat_mul]

theorem proof_offset (r : Request) (i : Nat) :
    r.proofs + word i * 48#64 = (proofSlot r.out i).base := by
  rw [BitVec.mul_comm,proofSlot,regionSlice,BitVec.ofNat_mul];rfl

theorem point_next (r : Request) (i : Nat) :
    r.work + word i * 144#64 + 524288#64 = (pointSlot r.points i).base := by
  rw [← point_offset,BitVec.add_assoc,BitVec.add_comm _ 524288#64,← BitVec.add_assoc]
  rfl

theorem loop_branch (he : e < 128) {limit : Nat} (fit : limit ≤ 128) :
    word e + 1#64 < word limit ↔ e+1 < limit := by
  rw [word_next,BitVec.lt_def,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

#print axioms shift_size
end Crypto.Kzg.Fk20
