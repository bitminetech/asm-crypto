import Proofs.BlsG2InSubgroup.Transition

set_option autoImplicit false
namespace Crypto.BlsG2InSubgroup
open EthLib.Cryptography.Bls (G2)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Poly1305 (Word)

def aggregate (m : Arm64.Memory) (p : Word) : Word :=
  let z := readFp2 m (p + 192#64)
  z.c0.orReduce ||| z.c1.orReduce

def bit (b : Bool) : Word := if b then 1#64 else 0#64

def accum (m : Arm64.Memory) (p : Word) : Nat → Word
  | 0 => 0#64
  | i+1 => accum m p i ||| m.read64 (p + BitVec.ofNat 64 (192 + 8 * i))

theorem accum_eq (m : Arm64.Memory) (p : Word) : accum m p 12 = aggregate m p := by
  simp [accum,aggregate,readFp2,Crypto.BlsFpNeg.ARM64.readWords,Words.orReduce,
    BitVec.or_assoc,BitVec.add_assoc]


private theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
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

theorem aggregate_zero {m : Arm64.Memory} {p : Word} {q : G2} (h : Holds m p q) :
    (aggregate m p == 0#64) = q.isInfinity := by
  have same := congrArg (fun v => v.2.2) h
  change (readFp2 m (p+192#64)).values = Crypto.BlsFp6Mul.fromFp2 q.z at same
  rw [EthLib.Cryptography.Bls.G1.isInfinity,BlsG2Double.zero_predicate,← same]
  rw [Bool.eq_iff_iff,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq]
  unfold aggregate
  dsimp only
  rw [BitVec.or_eq_zero_iff]
  exact and_congr (zero_reduce _) (zero_reduce _)

theorem flag_correct {m : Arm64.Memory} {p : Word} {q : G2} (h : Holds m p (residual q))
    (curve : BlsG2Double.onCurve q) :
    bit (aggregate m p == 0#64) = bit (G2.inSubgroup q) := by
  rw [aggregate_zero h,← reference_agrees q curve]
  rfl

#print axioms flag_correct
end Crypto.BlsG2InSubgroup
