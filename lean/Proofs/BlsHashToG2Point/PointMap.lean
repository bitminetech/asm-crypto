import Proofs.BlsHashToG2Point.Initialize

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

set_option backward.isDefEq.respectTransparency true
open Crypto.Baseline (Address Region)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsSimpleSwu (coordinates encoded_reduced)
open Crypto.BlsG2Double (pointValue readPoint pointRegion)
open Crypto.BlsG2Mul (Holds)
open EthLib.Cryptography.Bls (BlsError)

variable {m n : Arm64.Memory} {p q : Address} {u : Fp2} {a b : Fp2 × Fp2}

def affine (m : Arm64.Memory) (p : Address) : BlsSimpleSwu.Point :=
  ((readFp2 m p).values,(readFp2 m (p+96#64)).values)

def Affine (m : Arm64.Memory) (p : Address) (a : Fp2 × Fp2) : Prop :=
  affine m p = coordinates a

def Reduced (m : Arm64.Memory) (p : Address) : Prop :=
  reduced (readFp2 m p).values ∧ reduced (readFp2 m (p+96#64)).values

theorem Affine.canonical (h : Affine m p a) : Reduced m p := by
  change reduced (affine m p).1 ∧ reduced (affine m p).2
  rw [show affine m p = coordinates a from h]
  exact ⟨encoded_reduced _, encoded_reduced _⟩

theorem Affine.preserve (h : Affine m p a) (v : (⟨p,192⟩ : Region).Valid)
    (eq : Same m n ⟨p,192⟩) : Affine n p a := by
  have part (k : Nat) (ok : k+96 ≤ 192) :
      readFp2 n (p+BitVec.ofNat 64 k) = readFp2 m (p+BitVec.ofNat 64 k) := by
    apply fp2_bytes_agree _ _ (HMACSHA256.regionSlice_valid _ k 96 v ok)
    exact eq.sub (HMACSHA256.regionSlice_inside _ k 96 v ok)
  have low : readFp2 n p = readFp2 m p := by simpa using part 0 (by decide)
  have high : readFp2 n (p+96#64) = readFp2 m (p+96#64) := part 96 (by decide)
  unfold Affine affine
  rw [low,high]
  exact h

structure SwuResult (m n : Arm64.Memory) (p q code : Address) : Prop where
  status : code = BlsSimpleSwu.status (readFp2 m p).values
  result : ∀ x, BlsSimpleSwu.reference (readFp2 m p).values = some x → affine n q = x

theorem SwuResult.ok {code : Address} (r : SwuResult m n p q code)
    (input : (readFp2 m p).values = fromFp2 u) (ok : simpleSwu u = .ok a) :
    code = 0#64 ∧ Affine n q a := by
  have ref := swu_value u input
  rw [ok] at ref
  have hit : BlsSimpleSwu.reference (readFp2 m p).values = some (coordinates a) := ref
  refine ⟨?_,r.result _ hit⟩
  rw [r.status,BlsSimpleSwu.status,hit]
  rfl

theorem SwuResult.error {code : Address} (r : SwuResult m n p q code)
    (input : (readFp2 m p).values = fromFp2 u) {err : BlsError} (bad : simpleSwu u = .error err) :
    code = 10#64 := by
  rw [r.status,BlsSimpleSwu.status,swu_value u input,bad]
  rfl

theorem Affine.mapped (h : Affine m p a)
    (result : pointValue n q = BlsIsoMapG2.referenceValue (affine m p).1 (affine m p).2) :
    Holds n q (isoMapG2 a.1 a.2) := by
  rw [show affine m p = coordinates a from h] at result
  exact iso_value _ result

def Answer (l : Layout) (m : Arm64.Memory) (code : Address) : Prop :=
  code = status l.msg l.dst ∧ (code = 0#64 →
    represents l.msg l.dst (BlsG2Double.decode (readPoint m l.point)) ∧
    BlsG2Mul.Canonical m l.point)

variable {l : Layout} {err : BlsError}

theorem Answer.failure (h : reference l.msg l.dst = .error err) : Answer l m 10#64 := by
  refine ⟨?_,fun e => absurd e (by decide)⟩
  rw [status,h]
  rfl

theorem Answer.first (bad : simpleSwu (parameter (uniform l.msg l.dst) 0) = .error err) :
    Answer l m 10#64 :=
  failure ((reference_pair l.msg l.dst).trans (first_miss _ _ _ bad))

theorem Answer.second (ok : simpleSwu (parameter (uniform l.msg l.dst) 0) = .ok a)
    (bad : simpleSwu (parameter (uniform l.msg l.dst) 1) = .error err) : Answer l m 10#64 :=
  failure ((reference_pair l.msg l.dst).trans (second_miss _ _ _ _ ok bad))

theorem Answer.success (first : simpleSwu (parameter (uniform l.msg l.dst) 0) = .ok a)
    (second : simpleSwu (parameter (uniform l.msg l.dst) 1) = .ok b)
    (result : Holds m l.point (BlsClearCofactor.reference (sum a b))) : Answer l m 0#64 := by
  obtain ⟨code,point⟩ := cofactor_value a b first second result
  exact ⟨code.symm,fun _ => ⟨point,result.canonical⟩⟩

#print axioms Affine.canonical
#print axioms Affine.preserve
#print axioms SwuResult.ok
#print axioms SwuResult.error
#print axioms Affine.mapped
#print axioms Answer.failure
#print axioms Answer.first
#print axioms Answer.second
#print axioms Answer.success

end Crypto.BlsHashToG2Point
