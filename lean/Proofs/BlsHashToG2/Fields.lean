import Proofs.BlsHashToG2.Space
import Proofs.BlsG2Compress.ChildEncoding
import Proofs.BlsG2Compress.OutputMemory
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Neg (Point ValidCoordinate)
open Crypto.BlsFp6Mul (fromFp fromFp2 toFp fromFp_toFp)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsG2Compress (fieldBytes)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Montgomery (Limbs)

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b eq
  have limbs : a.limbs = b.limbs := Limbs.val_injective eq
  cases a
  cases b
  cases limbs
  rfl

private theorem canonical_decode (w : FieldElement) (a : Fp) (same : ofLE w = fromFp a)
    (valid : ofLE w < modulus) : Crypto.BlsFpCanonical.decode w valid = a := by
  apply fromFp_injective
  unfold Crypto.BlsFpCanonical.decode fromFp
  rw [Limbs.val_ofNat, Nat.mod_eq_of_lt]
  · exact same
  · exact valid.trans (by decide +kernel : modulus < 2 ^ (32 * 12))

private theorem field_encoding (w : FieldElement) (a : Fp) (same : ofLE w = fromFp a) :
    Crypto.BlsFpToBytes.reference w = (fieldBytes a).toList := by
  have valid : ofLE w < modulus := same.symm ▸ a.lt
  unfold Crypto.BlsFpToBytes.reference
  rw [dif_pos valid, canonical_decode w a same valid]
  rfl


theorem encoded_fields (x y : Element) (xy : Fp2 × Fp2)
    (matched : (representative x, representative y) = (fromFp2 xy.1,fromFp2 xy.2)) :
    ValidCoordinate x ∧ ValidCoordinate y ∧
    (BlsFpToBytes.reference x.c0 ++ BlsFpToBytes.reference x.c1 ++
      BlsFpToBytes.reference y.c0 ++ BlsFpToBytes.reference y.c1) = (encode xy).data.toList := by
  have x0 : ofLE x.c0 = fromFp xy.1.c0 := congrArg (fun z => z.1.1) matched
  have x1 : ofLE x.c1 = fromFp xy.1.c1 := congrArg (fun z => z.1.2) matched
  have y0 : ofLE y.c0 = fromFp xy.2.c0 := congrArg (fun z => z.2.1) matched
  have y1 : ofLE y.c1 = fromFp xy.2.c1 := congrArg (fun z => z.2.2) matched
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · change ofLE x.c0 < modulus
    rw [x0]
    exact xy.1.c0.lt
  · change ofLE x.c1 < modulus
    rw [x1]
    exact xy.1.c1.lt
  · change ofLE y.c0 < modulus
    rw [y0]
    exact xy.2.c0.lt
  · change ofLE y.c1 < modulus
    rw [y1]
    exact xy.2.c1.lt
  · rw [field_encoding _ _ x0,field_encoding _ _ x1,field_encoding _ _ y0,field_encoding _ _ y1]
    simp only [encode,ByteArray.data_append,Array.toList_append]
    rfl

def fields (m : Arm64.Memory) (p : Address) : List UInt8 :=
  (readWords m p).bytes.toList ++ (readWords m (p+48#64)).bytes.toList ++
  (readWords m (p+96#64)).bytes.toList ++ (readWords m (p+144#64)).bytes.toList

theorem fields_length (m : Arm64.Memory) (p : Address) : (fields m p).length = 192 := by
  simp [fields]

theorem field_output {m : Arm64.Memory} {p : Address} {x y : Element} {a : Point}
    {msg dst : ByteArray} {n : Nat}
    (fits : required msg dst ≤ n)
    (rep : BlsHashToG2Point.represents msg dst (BlsG2Double.decode a))
    (finite : (BlsG2Double.decode a).isInfinity = false)
    (matched : (representative x,representative y) = BlsG2Affine.reference a)
    (first : (readWords m p).bytes.toList = BlsFpToBytes.reference x.c0)
    (second : (readWords m (p+48#64)).bytes.toList = BlsFpToBytes.reference x.c1)
    (third : (readWords m (p+96#64)).bytes.toList = BlsFpToBytes.reference y.c0)
    (fourth : (readWords m (p+144#64)).bytes.toList = BlsFpToBytes.reference y.c1) :
    status msg dst n = 0#64 ∧ ∃ b, reference msg dst = .ok b ∧ b.data.toList = fields m p := by
  have r := affine_bytes fits rep
  have valid := encoded_fields x y (BlsG2Affine.decode a).toAffine matched
  refine ⟨by rw [r.1,finite];rfl,_,r.2 finite,?_⟩
  rw [BlsG2Affine.reference_decoded,fields,first,second,third,fourth]
  exact valid.2.2.symm

theorem canonical_point {m : Arm64.Memory} {p : Address} (h : BlsG2Mul.Canonical m p) :
    BlsG2Neg.Valid (readPoint m p) :=
  BlsG2Double.input_canonical ⟨p,p,p,pointRegion p⟩ m h

theorem infinity {m : Arm64.Memory} {p : Address} (h : BlsG2Mul.Canonical m p) :
    (BlsG2Double.decode (readPoint m p)).isInfinity =
      decide (ofLE (readWords m (p+192#64)).bytes = 0 ∧ ofLE (readWords m (p+240#64)).bytes = 0) := by
  rw [← decode_eq,BlsG2Compress.infinity_agrees _ (canonical_point h)]
  simp only [readPoint,readFp2,BitVec.add_assoc]
  rfl

#print axioms encoded_fields
#print axioms fields_length
#print axioms field_output
#print axioms canonical_point
#print axioms infinity

end Crypto.BlsHashToG2
