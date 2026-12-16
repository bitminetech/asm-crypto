import Proofs.KzgQuotientInDomain.Scalar

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain

open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeQuotientEvalWithinDomain rootsOfUnityBrp)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)
open Crypto.Kzg.BatchInverse (suffix)

def domain := (rootsOfUnityBrp 4096).toList
def denom (z w : Fr) := z * (z - w)
def denominators (z : Fr) (ws : List Fr) := ws.map (denom z)
def inverses (z : Fr) (ws : List Fr) := (suffix Fr.one (denominators z ws)).1

theorem domain_length : domain.length = 4096 := by
  simpa only [domain,Array.length_toList,Domain.reference,Array.size_map] using Domain.reference_size

theorem inverse_length (z : Fr) (ws : List Fr) : (inverses z ws).length = ws.length := by
  rw [inverses,BatchInverse.suffix_length,denominators,List.length_map]

theorem batch (z : Fr) (ws : List Fr) :
    BatchInverse.reference ((denominators z ws).map encodeValue) = (inverses z ws).map encodeValue :=
  BatchInverse.start _

def step (z y result : Fr) (item : (Fr × Fr) × Fr) :=
  let ((w,p),inv) := item
  if w == z then result else result + ((p - y) * w) * inv

def sum (z y initial : Fr) (roots values reciprocals : List Fr) :=
  ((roots.zip values).zip reciprocals).foldl (step z y) initial

@[simp] theorem nil (z y r : Fr) (values reciprocals : List Fr) :
    sum z y r [] values reciprocals = r := rfl

theorem skip (z y r w p v : Fr) (ws ps vs : List Fr) (eq : encodeValue w = encodeValue z) :
    sum z y r (w::ws) (p::ps) (v::vs) = sum z y r ws ps vs := by
  simp only [sum,List.zip_cons_cons,List.foldl_cons,step,if_pos ((same w z).mp eq)]

theorem include_term (z y r w p v : Fr) (ws ps vs : List Fr) (ne : encodeValue w ≠ encodeValue z) :
    sum z y r (w::ws) (p::ps) (v::vs) = sum z y (r + ((p-y)*w)*v) ws ps vs := by
  simp only [sum,List.zip_cons_cons,List.foldl_cons,step,if_neg (mt (same w z).mpr ne)]

def compute (z y : Fr) (poly : List Fr) (ws : Array Fr) :=
  ((ws.zip poly.toArray).zip (Fr.batchInverse (ws.map (denom z)))).foldl (step z y) Fr.zero

theorem compute_eq (z y : Fr) (poly : List Fr) (ws : Array Fr) :
    compute z y poly ws = sum z y Fr.zero ws.toList poly (inverses z ws.toList) := by
  simp only [compute,← Array.foldl_toList, Array.toList_zip,Fr.batchInverse,
    Array.toList_map,sum,inverses,denominators,suffix]

theorem upstream (z y : Fr) (poly : List Fr) :
    computeQuotientEvalWithinDomain z poly.toArray y =
      sum z y Fr.zero domain poly (inverses z domain) :=
  compute_eq z y poly (rootsOfUnityBrp 4096)

theorem reference_sum (z y : Fr) (poly : List Fr) :
    reference (encodeValue z) (poly.map encodeValue) (encodeValue y) =
      encodeValue (sum z y Fr.zero domain poly (inverses z domain)) := by
  simp [reference,decode_encodeValue,List.map_map,Function.comp_def,upstream]

#print axioms reference_sum
end Crypto.Kzg.QuotientInDomain
