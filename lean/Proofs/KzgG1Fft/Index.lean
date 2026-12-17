import Proofs.KzgG1Fft.Request

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Kzg.Fft (low high twiddle low_lt high_lt root_lt width_pos mask_word stageSize step_fit half_count)

structure Cursor where
  d : Nat
  m : Nat
  j : Nat

namespace Cursor
def half (c : Cursor) := 2^c.d
def lo (c : Cursor) := low c.half c.j
def hi (c : Cursor) := high c.half c.j
def root (c : Cursor) := twiddle c.m c.half c.j

structure Valid (c : Cursor) (k : Nat) : Prop where
  depth : c.d < k
  size : 2^k = c.m * (2*c.half)
  ordinal : c.j < c.m * c.half

theorem valid {d m j k : Nat} (total : d+(m+1) = k) (hj : j < 2^m * 2^d) :
    Valid ⟨d,2^m,j⟩ k :=
  ⟨show d < k by omega,stageSize total,hj⟩

variable {c : Cursor} {k : Nat}

theorem Valid.lo (h : c.Valid k) : c.lo < 2^k := low_lt h.size h.ordinal
theorem Valid.hi (h : c.Valid k) : c.hi < 2^k := high_lt h.size h.ordinal
theorem Valid.root (h : c.Valid k) : c.root < 2^k := root_lt h.size h.ordinal
theorem order (c : Cursor) : c.lo < c.hi := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem Valid.count (h : c.Valid k) : c.m * c.half = 2^k / 2 := by
  rw [h.size,← Nat.mul_assoc,Nat.mul_comm c.m 2,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

theorem Valid.bound (h : c.Valid k) (hk : k < 59) : c.j+1 < 2^64 := by
  have a := h.ordinal
  rw [h.count] at a
  have := Crypto.Kzg.Fft.pow_fit (k := k) (by omega)
  omega

theorem index_sum (c : Cursor) : c.lo + c.j % c.half = c.j + c.j := by
  rw [lo,low,Nat.mul_assoc]
  have := Nat.div_add_mod c.j c.half
  omega

abbrev word (n : Nat) := BitVec.ofNat 64 n

theorem Valid.mask (h : c.Valid k) (hk : k < 59) :
    word c.j &&& (word c.half - 1#64) = word (c.j % c.half) :=
  mask_word (by have := h.bound hk;omega) (h.depth.trans (by omega))

theorem Valid.lower (h : c.Valid k) (hk : k < 59) :
    word c.j + word c.j - (word c.j &&& (word c.half - 1#64)) = word c.lo := by
  have eq : word c.j + word c.j = word c.lo + word (c.j % c.half) := by
    simpa only [word,BitVec.ofNat_add] using congrArg word c.index_sum.symm
  rw [h.mask hk,eq,BitVec.add_sub_cancel]

theorem upper (c : Cursor) : word c.lo + word c.half = word c.hi := by
  simp only [word,hi,high,lo,BitVec.ofNat_add]

theorem Valid.factor (h : c.Valid k) (hk : k < 59) :
    word c.m * (word c.j &&& (word c.half - 1#64)) = word c.root := by
  rw [h.mask hk]
  simp only [word,Cursor.root,twiddle,BitVec.ofNat_mul]

#print axioms Valid.lower
end Cursor
end Crypto.Kzg.G1Fft
