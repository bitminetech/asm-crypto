import Proofs.BlsPairingCheck.Layout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)

theorem Layout.next_pair (l : Layout) (i : Nat) : l.current i + 432#64 = l.current (i+1) := by
  unfold current
  rw [show 8 + 432*(i+1) = (8 + 432*i)+432 by omega,BitVec.ofNat_add (8+432*i) 432]
  exact BitVec.add_assoc _ _ _

theorem dec_remaining (n : Nat) : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem dec_signed (n : Nat) : BitVec.ofNat 64 (n+1) + (-1#64) = BitVec.ofNat 64 n := by
  rw [← BitVec.sub_eq_add_neg,dec_remaining]

theorem word_eq {n : Nat} (bound : n < 2^64) (v : Nat) (fit : v < 2^64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 v ↔ n = v := by
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  have := congrArg BitVec.toNat eq
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt fit] using this

#print axioms Layout.next_pair
#print axioms dec_remaining
#print axioms dec_signed
#print axioms word_eq

end Crypto.BlsPairingCheck
