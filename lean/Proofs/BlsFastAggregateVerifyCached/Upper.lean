import Proofs.BlsFastAggregateVerifyCached.Child

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained Input)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m u n : Arm64.Memory} {keys : KeyTable} {old : Cache} {p : G1 Fp} {i : Nat}

open Crypto.HMACSHA256 (regionSlice_inside)

theorem Child.upper (r : Child k u n) (v : Space l k msg dst)
    (saved : Unchanged m u k.localFrame) {off len : Nat} (lo : 288 ≤ off)
    (hi : off + len ≤ k.own) : Unchanged m n (regionSlice k.localFrame off len) := by
  intro x hit
  have loc := regionSlice_inside _ _ _ v.local_valid hi x hit
  have split := regionSlices_disjoint k.localFrame 144 144 off len v.local_valid lo hi
  exact (r.local v x loc (fun w => split x ⟨w,hit⟩)).trans (saved x loc)

theorem Child.saved (r : Child k u n) (v : Space l k msg dst)
    (intact : Unchanged m u k.localFrame) {off len : Nat} (lo : 288 ≤ off)
    (size : off + len = k.own) : Unchanged m n (stackRegion k.sp len) := by
  have t := r.upper v intact lo size.le
  unfold Stack.localFrame at t
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ off _ (by omega),show k.own - off = len by omega] at t
  exact t

#print axioms Child.upper
#print axioms Child.saved

end Crypto.BlsFastAggregateVerifyCached
