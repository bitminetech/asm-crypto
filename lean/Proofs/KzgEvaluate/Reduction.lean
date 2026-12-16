import Reference.KzgEvaluate
import Proofs.KzgQuotientInDomain.Reduction

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate

open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (evaluatePolynomialInEvaluationForm evaluatePolynomialInEvaluationFormAux
  rootsOfUnityBrp)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)
open Crypto.Kzg.BatchInverse (suffix)
open Crypto.Kzg.QuotientInDomain (domain domain_length same)

def denom (z w : Fr) := z - w
def denominators (z : Fr) (ws : List Fr) := ws.map (denom z)
def inverses (z : Fr) (ws : List Fr) := (suffix Fr.one (denominators z ws)).1

theorem inverse_length (z : Fr) (ws : List Fr) : (inverses z ws).length = ws.length := by
  rw [inverses,BatchInverse.suffix_length,denominators,List.length_map]

theorem batch (z : Fr) (ws : List Fr) :
    BatchInverse.reference ((denominators z ws).map encodeValue) = (inverses z ws).map encodeValue :=
  BatchInverse.start _

def lookup (z : Fr) (ws ps : List Fr) := (ps.zip ws).find? (·.2 == z)

theorem hit (z w p : Fr) (ws ps : List Fr) (eq : encodeValue w = encodeValue z) :
    lookup z (w::ws) (p::ps) = some (p,w) := by
  simp only [lookup,List.zip_cons_cons,List.find?_cons,(same w z).mp eq]

theorem miss (z w p : Fr) (ws ps : List Fr) (ne : encodeValue w ≠ encodeValue z) :
    lookup z (w::ws) (p::ps) = lookup z ws ps := by
  simp only [lookup,List.zip_cons_cons,List.find?_cons,Bool.eq_false_iff.mpr (mt (same w z).mpr ne)]

def step (a : Fr) (item : (Fr × Fr) × Fr) :=
  let ((p,w),v) := item
  a + p * w * v

def sum (initial : Fr) (roots values reciprocals : List Fr) :=
  ((values.zip roots).zip reciprocals).foldl step initial

@[simp] theorem nil (r : Fr) (values reciprocals : List Fr) :
    sum r [] values reciprocals = r := by simp [sum]

theorem advance (r w p v : Fr) (ws ps vs : List Fr) :
    sum r (w::ws) (p::ps) (v::vs) = sum (r + p*w*v) ws ps vs := rfl

def finish (z a : Fr) :=
  (a * (Fr.powNat z 4096 - Fr.one)) * (Fr.ofNat 4096).inverse

def evaluate (z : Fr) (ws ps : List Fr) :=
  match lookup z ws ps with
  | some (y,_) => y
  | none => finish z (sum Fr.zero ws ps (inverses z ws))

theorem paired (z : Fr) (ws ps : List Fr) (h : ps.length = ws.length) :
    (ps.zip ws).map (fun pair => z - pair.2) = denominators z ws := by
  induction ws generalizing ps with
  | nil => simp [denominators]
  | cons w ws ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      rw [List.zip_cons_cons,List.map_cons,ih ps (Nat.succ.inj h)]
      rfl

theorem width : (Fr.ofNat 4096).val = 4096 := by decide +kernel

theorem compute_eq (z : Fr) (poly : List Fr) (ws : Array Fr)
    (hp : poly.length = 4096) (hw : ws.toList.length = 4096) :
    evaluatePolynomialInEvaluationFormAux poly.toArray ws z = evaluate z ws.toList poly := by
  simp only [evaluatePolynomialInEvaluationFormAux,evaluate,lookup,List.size_toArray,hp,
    ← Array.find?_toList,Array.toList_zip]
  split <;> rename_i he <;> rw [he]
  simp only [← Array.foldl_toList,Array.toList_zip,Fr.batchInverse,
    Array.toList_map,paired z ws.toList poly (hp.trans hw.symm),
    sum,inverses,suffix,finish]
  change _ * (Fr.powNat z (Fr.ofNat 4096).val - Fr.one) * _ = _
  rw [width]
  rfl

theorem upstream (z : Fr) (poly : List Fr) (h : poly.length = 4096) :
    evaluatePolynomialInEvaluationForm poly.toArray z = .ok (evaluate z domain poly) := by
  unfold evaluatePolynomialInEvaluationForm
  rw [if_neg (not_not.mpr (by rw [List.size_toArray,h]; rfl))]
  exact congrArg Except.ok (compute_eq z poly _ h domain_length)

theorem reference_eval (z : Fr) (poly : List Fr) (h : poly.length = 4096) :
    reference (encodeValue z) (poly.map encodeValue) =
      .ok (encodeValue (evaluate z domain poly)) := by
  simp [reference,decode_encodeValue,List.map_map,Function.comp_def,upstream z poly h]
  rfl

#print axioms reference_eval
end Crypto.Kzg.Evaluate
