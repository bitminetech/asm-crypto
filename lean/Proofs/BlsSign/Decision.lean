import Proofs.BlsSign.Decoded

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open EthLib.Cryptography.Bls (G1 G2 BlsError)

variable {l : Layout} {top code : Address} {depth : Nat} {m n : Arm64.Memory} {q : G2}

theorem Space.narrow (h : Space l top depth) {k : Nat} (b : k ≤ depth) : Space l top k :=
  ⟨h.valid,Nat.le_trans b h.available,fun p v => h.key p ⟨h.sub b v.1,v.2⟩,
    fun p v => h.scratch p ⟨h.sub b v.1,v.2⟩,
    fun p v => h.output p ⟨h.sub b v.1,v.2⟩⟩

theorem worker_error {err : BlsError} (h : BlsHashToG2Point.Answer l.child m code)
    (value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .error err) : code = 10#64 := by
  have status : code = BlsHashToG2Point.status l.msg EthLib.Cryptography.Bls.Signatures.DST := h.1
  rw [status,BlsHashToG2Point.status,value]
  rfl

structure Computed (l : Layout) (m : Arm64.Memory) (q : G2) : Prop where
  value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .ok q
  point : G1.projectiveEq (BlsG2Double.decode (readPoint m l.temp)) q = true
  canonical : BlsG2Mul.Canonical m l.temp

theorem worker_ok (h : BlsHashToG2Point.Answer l.child m code)
    (value : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .ok q) : code = 0#64 ∧ Computed l m q := by
  have status : code = BlsHashToG2Point.status l.msg EthLib.Cryptography.Bls.Signatures.DST := h.1
  rw [BlsHashToG2Point.status,value] at status
  have ok : code = 0#64 := status
  obtain ⟨⟨u,v,point⟩,valid⟩ := h.2 ok
  change BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .ok u at v
  have same : u = q := Except.ok.inj (v.symm.trans value)
  subst u
  exact ⟨ok,value,point,valid⟩

#print axioms Space.narrow
#print axioms worker_error
#print axioms worker_ok

end Crypto.BlsSign
