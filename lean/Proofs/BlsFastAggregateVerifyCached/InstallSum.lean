import Proofs.BlsFastAggregateVerifyCached.Upper
import Proofs.BlsFastAggregateVerifyCached.SumState
import Proofs.BlsG1AddAffine.CopyValues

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


open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsG1Double (coordinates)

def installSum (k : Stack) (u : Arm64.Memory) := copyWords u k.body (temporary k).base 18

theorem Space.sum_local (v : Space l k msg dst) (u : Arm64.Memory) :
    Local k 144 u (installSum k u) := by
  have room := Nat.le_trans (show 144 ≤ 288 by decide) v.localRoom
  suffices h : ∀ i ≤ 18, Local k 144 u (copyWords u k.body (temporary k).base i) from h 18 le_rfl
  intro i hi
  induction i with
  | zero => exact Local.refl _ _ _
  | succ i ih =>
    exact (ih (by omega)).put v room (off := 8 * i) (by omega)
      (u.read64 ((temporary k).base + BitVec.ofNat 64 (8 * i)))

theorem Space.sum_saved (v : Space l k msg dst) (u : Arm64.Memory)
    {off len : Nat} (lo : 144 ≤ off) (size : off + len = k.own) :
    Unchanged u (installSum k u) (stackRegion k.sp len) := by
  have t := (v.sum_local u).saved v size.le lo
  unfold Stack.localFrame at t
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ off _ (by omega),show k.own - off = len by omega] at t
  exact t

theorem SumState.install {q : G1 Fp} (v : Space l k msg dst)
    (s : SumState l k m keys old p u) (value : pointValue u (temporary k).base = coordinates q) :
    SumState l k m keys old q (installSum k u) := by
  have f := (v.sum_local u).frame (Nat.le_trans (by decide : 144 ≤ 288) v.localRoom) v.room
  exact ⟨(BlsG1AddAffine.copied_point _ _ _).trans value,f.preserved v s.table,
    (f.output v).trans s.zero,s.effect.trans (f.effect l)⟩

#print axioms Space.sum_local
#print axioms Space.sum_saved
#print axioms SumState.install

end Crypto.BlsFastAggregateVerifyCached
