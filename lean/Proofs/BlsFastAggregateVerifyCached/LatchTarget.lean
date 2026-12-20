import Proofs.BlsFastAggregateVerifyCached.InstallSum

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

theorem subtract_one (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem latch_target {n : Nat} {tail : List Nat} {l : Layout}
    (v : l.table.Valid) (length : n + tail.length = l.table.indices.length)
    (base off done loop : Address) (a b : Address)
    (eqDone : off + a = done) (eqLoop : off + b = loop) :
    base + off + (if BitVec.ofNat 64 tail.length = 0#64 then a else b) =
      if tail = [] then base + done else base + loop := by
  have h := v.small.2
  have eq : BitVec.ofNat 64 tail.length = 0#64 ↔ tail = [] := by
    constructor
    · intro e
      have z := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : tail.length < 2^64)] at z
      exact List.length_eq_zero_iff.mp z
    · rintro rfl;rfl
  simp only [eq]
  split <;> rw [BitVec.add_assoc] <;> simp_all only

#print axioms subtract_one
#print axioms latch_target

end Crypto.BlsFastAggregateVerifyCached
