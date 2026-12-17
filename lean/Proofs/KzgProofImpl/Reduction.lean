import Reference.KzgProofImpl
import Proofs.KzgEvaluate.Reduction

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ProofImpl

open EthLib.Cryptography.Kzg (TrustedSetup KZGProof computeKzgProofImpl computeQuotientEvalWithinDomain
  compressG1 g1LincombPoints rootsOfUnityBrp)
open EthLib.Cryptography.Bls (Fr G1 Fp)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)
open Crypto.Kzg.BatchInverse (suffix)
open Crypto.Kzg.QuotientInDomain (domain domain_length)

def shift (y : Fr) (xs : List Fr) := xs.map (· - y)
def reciprocals (z : Fr) (ws : List Fr) := (suffix Fr.one (shift z ws)).1

def choose (z y : Fr) (poly : List Fr) (args : Fr × Fr × Fr) :=
  let (w,a,v) := args
  if (w - z).isZero then computeQuotientEvalWithinDomain w poly.toArray y else a * v

def quotients (z y : Fr) (poly ws : List Fr) :=
  (ws.zip ((shift y poly).zip (reciprocals z ws))).map (choose z y poly)

theorem batch (z : Fr) (ws : List Fr) :
    BatchInverse.reference ((shift z ws).map encodeValue) =
      (reciprocals z ws).map encodeValue := BatchInverse.start _

theorem width (z y : Fr) (poly ws : List Fr) (h : poly.length = ws.length) :
    (quotients z y poly ws).length = ws.length := by
  simp only [quotients, List.length_map, List.length_zip, reciprocals,
    BatchInverse.suffix_length, shift, h, Nat.min_self]

def arrayValues (z y : Fr) (poly : List Fr) (ws : Array Fr) :=
  (ws.zip ((poly.toArray.map (· - y)).zip (Fr.batchInverse (ws.map (· - z))))).map
    (choose z y poly)

theorem array_eq (z y : Fr) (poly : List Fr) (ws : Array Fr) :
    arrayValues z y poly ws = (quotients z y poly ws.toList).toArray := by
  apply Array.toList_inj.mp
  simp only [arrayValues,Array.toList_map,Array.toList_zip,Fr.batchInverse,
    quotients,reciprocals,shift,suffix]

theorem upstream {poly : List Fr} {z y : Fr} {st : TrustedSetup} {p : G1 Fp}
    (h : poly.length = 4096) (value : y = Evaluate.evaluate z domain poly)
    (eq : g1LincombPoints st.g1LagrangeBrp.toArray (quotients z y poly domain).toArray = .ok p) :
    reference st poly.toArray z = .ok (⟨compressG1 p⟩,y) := by
  unfold reference computeKzgProofImpl
  rw [Evaluate.upstream z poly h, ← value]
  change (g1LincombPoints st.g1LagrangeBrp.toArray
    (arrayValues z y poly (rootsOfUnityBrp 4096)) >>=
    fun point => pure ((⟨compressG1 point⟩ : KZGProof), y)) = _
  rw [array_eq]
  unfold domain at eq
  rw [eq]
  rfl

#print axioms upstream
end Crypto.Kzg.ProofImpl
