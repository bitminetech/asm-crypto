import Proofs.BlsMillerLoop.Buffers

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)

def parameter : Word := 0xd201000000010000#64

theorem parameter_nat : parameter.toNat = blsX := by decide +kernel

theorem parameter_bit {i : Nat} (bound : i ≤ 62) : parameter.getLsbD i = bit i := by
  have all : ∀ j : Fin 63, parameter.getLsbD j.val = bit j.val := by decide +kernel
  exact all ⟨i,by omega⟩

theorem parameter_shift {i : Nat} (bound : i ≤ 62) :
    (parameter >>> i) &&& 1#64 = if bit i then 1#64 else 0#64 := by
  have all : ∀ j : Fin 63, (parameter >>> j.val) &&& 1#64 = if bit j.val then 1#64 else 0#64 := by
    decide +kernel
  exact all ⟨i,by omega⟩

theorem shift_index {i : Nat} (bound : i ≤ 62) :
    ((BitVec.ofNat 64 i).setWidth 6).toNat = i := by
  simp;omega

theorem index_word {i : Nat} (bound : i ≤ 62) : (BitVec.ofNat 64 i).toNat = i :=
  Nat.mod_eq_of_lt (by omega : i < 2^64)

theorem previous (i : Nat) : BitVec.ofNat 64 (i+1) - 1#64 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem previous_signed {i : Nat} (bound : i ≤ 62) :
    (BitVec.ofNat 64 i - 1#64).toInt = (i : Int) - 1 := by
  have all : ∀ j : Fin 63, (BitVec.ofNat 64 j.val - 1#64).toInt = (j.val : Int) - 1 := by
    decide +kernel
  exact all ⟨i,by omega⟩

variable {b : Buffers} {i : Nat}

theorem Buffers.Valid.count (v : b.Valid) : b.count < 2^64 := by have := v.bound;omega

theorem remaining_word (v : b.Valid) (h : i < b.count) :
    (BitVec.ofNat 64 (b.count-i)).toNat = b.count-i :=
  Nat.mod_eq_of_lt (by have := v.count;omega : b.count-i < 2^64)

theorem remaining_decrement (h : i < b.count) :
    BitVec.ofNat 64 (b.count-i) - 1#64 = BitVec.ofNat 64 (b.count-(i+1)) := by
  rw [show b.count-i = (b.count-(i+1))+1 by omega,previous]

theorem remaining_zero_iff (v : b.Valid) (h : i < b.count) :
    BitVec.ofNat 64 (b.count-i) - 1#64 = 0#64 ↔ i+1 = b.count := by
  rw [remaining_decrement h]
  constructor
  · intro eq
    by_contra ne
    have k := remaining_word v (by omega : i+1 < b.count)
    rw [eq,BitVec.toNat_zero] at k
    omega
  · intro eq;rw [eq,Nat.sub_self]

theorem Buffers.row_next (b : Buffers) (i : Nat) : b.row i + 576#64 = b.row (i+1) :=
  (addr_next _ _).symm

#print axioms parameter_nat
#print axioms parameter_bit
#print axioms parameter_shift
#print axioms shift_index
#print axioms index_word
#print axioms previous
#print axioms previous_signed
#print axioms Buffers.Valid.count
#print axioms remaining_word
#print axioms remaining_decrement
#print axioms remaining_zero_iff
#print axioms Buffers.row_next

end Crypto.BlsMillerLoop
