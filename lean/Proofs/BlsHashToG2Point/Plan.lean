import Reference.BlsHashToG2Point
import Proofs.BlsHashToG2Point.IsoCurve
import Proofs.BlsXmd.Limits

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open EthLib.Cryptography.Bls (BlsError Fp)
open Crypto.BlsXmd (expansion expansion_size)

def uniform (msg dst : ByteArray) := expansion msg dst 256

def field (bytes : ByteArray) (off : Nat) : Fp :=
  BlsFpFromBytes64.reference (bytes.extract off (off+64))

def parameter (bytes : ByteArray) (i : Fin 2) : Fp2 :=
  ⟨field bytes (64 * (i.val*2)), field bytes (64 * (i.val*2+1))⟩

theorem uniform_size (msg dst : ByteArray) : (uniform msg dst).size = 256 := expansion_size ..

theorem field_size (msg dst : ByteArray) (i : Fin 4) :
    ((uniform msg dst).extract (64*i.val) (64*i.val + 64)).size = 64 := by
  rw [ByteArray.size_extract,uniform_size]
  omega

theorem hash_to_field (msg dst : ByteArray) :
    hashToFieldFp2 msg dst 2 = .ok (Vector.ofFn (parameter (uniform msg dst))) := by
  have h : expandMessageXmd msg dst (2 * 2 * 64) = .ok (uniform msg dst) :=
    BlsXmd.ethlib msg dst 256 (by decide)
  unfold hashToFieldFp2
  dsimp only
  rw [h]
  rfl

def sum (a b : Fp2 × Fp2) : G2 := G1.add (isoMapG2 a.1 a.2) (isoMapG2 b.1 b.2)

def mapPair (u v : Fp2) : Except BlsError G2 := do
  let a ← simpleSwu u
  let b ← simpleSwu v
  return clearCofactor (sum a b)

def fromFields (us : Vector Fp2 2) : Except BlsError G2 := do
  let (x0,y0) ← simpleSwu us[0]
  let (x1,y1) ← simpleSwu us[1]
  return clearCofactor (G1.add (isoMapG2 x0 y0) (isoMapG2 x1 y1))

theorem fields_pair (f : Fin 2 → Fp2) : fromFields (Vector.ofFn f) = mapPair (f 0) (f 1) := by
  simp only [fromFields,Vector.getElem_ofFn,mapPair]
  have eq0 (h : 0 < 2) : (⟨0,h⟩ : Fin 2) = 0 := rfl
  have eq1 (h : 1 < 2) : (⟨1,h⟩ : Fin 2) = 1 := rfl
  simp only [eq0,eq1]
  generalize simpleSwu (f 0) = first
  generalize simpleSwu (f 1) = second
  cases first with
  | error => rfl
  | ok a =>
    cases a
    cases second with
    | error => rfl
    | ok b => cases b; rfl

theorem reference_bind (msg dst : ByteArray) :
    reference msg dst = (hashToFieldFp2 msg dst 2 >>= fromFields) := rfl

theorem ok_bind {α β γ : Type} (x : α) (k : α → Except β γ) :
    (Except.ok x >>= k) = k x := rfl

theorem bind_ok (f : Fin 2 → Fp2) :
    ((Except.ok (Vector.ofFn f) : Except BlsError _) >>= fromFields) = mapPair (f 0) (f 1) :=
  (ok_bind (Vector.ofFn f) fromFields).trans (fields_pair f)

theorem reference_pair (msg dst : ByteArray) :
    reference msg dst = mapPair (parameter (uniform msg dst) 0) (parameter (uniform msg dst) 1) := by
  rw [reference_bind,hash_to_field]
  exact bind_ok _

theorem first_miss (u v : Fp2) (err : BlsError) (miss : simpleSwu u = .error err) :
    mapPair u v = .error err := by
  rw [mapPair,miss]; rfl

theorem second_miss (u v : Fp2) (a : Fp2 × Fp2) (err : BlsError)
    (ok : simpleSwu u = .ok a) (miss : simpleSwu v = .error err) :
    mapPair u v = .error err := by
  simp only [mapPair,ok,miss]; rfl

theorem mapped (u v : Fp2) (a b : Fp2 × Fp2)
    (first : simpleSwu u = .ok a) (second : simpleSwu v = .ok b) :
    mapPair u v = .ok (clearCofactor (sum a b)) ∧
    G1.projectiveEq (BlsClearCofactor.reference (sum a b)) (clearCofactor (sum a b)) = true := by
  constructor
  · simp only [mapPair,first,second]; rfl
  · exact BlsClearCofactor.reference_agrees _ (sum_curve first second)

#print axioms uniform_size
#print axioms field_size
#print axioms hash_to_field
#print axioms fields_pair
#print axioms reference_bind
#print axioms ok_bind
#print axioms bind_ok
#print axioms reference_pair
#print axioms first_miss
#print axioms second_miss
#print axioms mapped

end Crypto.BlsHashToG2Point
