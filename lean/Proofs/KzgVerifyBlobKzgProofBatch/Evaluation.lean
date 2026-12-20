import Proofs.KzgVerifyBlobKzgProofBatch.ParseResult
import Proofs.KzgEvaluate.Layout

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack words residue slot words_length scalar_same words_same)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue encoded_canonical)
open Crypto.Kzg.BlobToKzgCommitment (values_array)
open Crypto.Kzg.QuotientInDomain (get_words read_scalar)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open EthLib.Base.ByteOrder (toLE ofLE)
open EthLib.Cryptography.Kzg (Blob Bytes48 blobToPolynomial computeChallenge evaluatePolynomialInEvaluationForm)

def evaluation (r : BlobRow) : Evaluate.Request := ⟨r.z.base,r.poly.base,r.temp.base,r.y.base⟩

variable {r : BlobRow} {f : Stack} {m t : Arm64.Memory} {b : Blob} {c : Bytes48}

theorem Valid.evaluation_layout (v : r.Valid) (space : f.Good)
    (aligned : f.low.toNat % 16 = 0) (offset : (f.caller-f.saved) % 8 = 0)
    (away : f.area.Disjoint r.scratch) : Evaluate.Layout r.evaluation f := by
  obtain ⟨temp,z,y,pt,tz,ty,zy⟩ := v.work
  have py : r.poly.Disjoint r.y := by
    have := v.ready.space
    have := v.range
    exact v.ready.separate (by omega) (by omega)
  refine ⟨⟨z.valid,v.buffer.valid,temp.valid,y.valid,?_,ty⟩,
    ⟨z.aligned,v.buffer.aligned,temp.aligned,y.aligned⟩,space,aligned,?_,offset⟩
  · rintro p (a|a) (d|d)
    · exact tz p ⟨d,a⟩
    · exact zy p ⟨a,d⟩
    · exact pt p ⟨a,d⟩
    · exact py p ⟨a,d⟩
  · rintro p ((h|h)|(h|h)) stack
    · exact away p ⟨stack,z.inside p h⟩
    · exact away p ⟨stack,v.buffer.inside p h⟩
    · exact away p ⟨stack,temp.inside p h⟩
    · exact away p ⟨stack,y.inside p h⟩

structure Inputs (r : BlobRow) (b : Blob) (c : Bytes48) (m : Arm64.Memory) : Prop where
  canonical : r.evaluation.Canonical m
  polynomial : blobToPolynomial b = .ok (r.evaluation.polynomial m).toArray
  z : residue m r.z.base = encodeValue (computeChallenge b ⟨c⟩)

theorem inputs (v : r.Valid) (parsed : Parsed r b m 0)
    (stable : ∀ p, r.poly.Contains p → t.cells p = m.cells p)
    (hash : readBytes t r.z.base 32 = Challenge.referenceBytes b c) :
    Inputs r b c t := by
  obtain ⟨_,canon,poly⟩ := parsed.result.resolve_right (by rintro ⟨bad,_⟩;cases bad)
  have z : residue t r.z.base = encodeValue (computeChallenge b ⟨c⟩) := by
    rw [read_scalar,hash,Challenge.referenceBytes_eq_computeChallenge]
    change ofLE (toLE 32 (encodeValue (computeChallenge b ⟨c⟩))) = _
    rw [EthLib.Base.ByteOrder.ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical _).trans (by decide))]
  have fits (i : Nat) (hi : i < 4096) : 32 * i + 32 ≤ r.poly.bytes := by
    change 32 * i + 32 ≤ 131072
    omega
  have eq (i : Nat) (hi : i < 4096) (p : Address) (hit : (slot r.poly i).Contains p) :
      t.cells p = m.cells p :=
    stable p (regionSlice_inside _ _ _ v.buffer.valid (fits i hi) p hit)
  have same : words r.poly t 0 4096 = words r.poly m 0 4096 :=
    words_same v.buffer.valid _ _ (by change 32 * (0 + 4096) ≤ 131072;decide)
      (fun i _ hi => eq i hi)
  refine ⟨⟨?_,?_⟩,?_,z⟩
  · change residue t r.z.base < _
    rw [z]
    exact encoded_canonical _
  · change ∀ w ∈ words r.poly t 0 4096, w < FrSub.modulus
    rw [same]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    have lt : i < 4096 := by rwa [words_length] at hi
    rw [get_words _ _ _ _ _ lt,Nat.zero_add]
    exact canon i lt
  · change blobToPolynomial b = .ok ((words r.poly t 0 4096).map decodeValue).toArray
    rw [same,values_array]
    exact poly

theorem Inputs.answer (h : Inputs r b c m) :
    evaluatePolynomialInEvaluationForm (r.evaluation.polynomial m).toArray (computeChallenge b ⟨c⟩) =
      .ok (r.evaluation.answer m) := by
  have eq : r.evaluation.atZ m = computeChallenge b ⟨c⟩ := by
    change decodeValue (residue m r.z.base) = _
    rw [h.z,decode_encodeValue]
  rw [← eq]
  exact Evaluate.upstream _ _ (Evaluate.Request.poly_length r.evaluation m)

#print axioms Valid.evaluation_layout
#print axioms inputs
#print axioms Inputs.answer
end Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
