import Proofs.BlsFastAggregateVerifyCached.SumState
import Proofs.BlsG1Double.FieldAdapter

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Bls (G1 Fp)

theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩


theorem reduced_zero (w : Words) : (w.orReduce == 0#64) = (w.value == 0) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact zero_reduce w

theorem SumState.infinity {l : Layout} {k : Stack} {keys : KeyTable} {c : Cache}
    {p : G1 Fp} {m n : Arm64.Memory} (sum : SumState l k m keys c p n) :
    ((readWords n (k.body+96#64)).value == 0) = p.isInfinity := by
  have h := congrArg (fun z => z.2.2) sum.acc
  change (readWords n (k.body+96#64)).value = BlsFp6Mul.fromFp p.z at h
  rw [h]
  exact (BlsG1Double.zero_predicate p.z).symm

#print axioms zero_reduce
#print axioms reduced_zero
#print axioms SumState.infinity

end Crypto.BlsFastAggregateVerifyCached
