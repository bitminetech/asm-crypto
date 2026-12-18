import Proofs.BlsHashToG2Point.Plan
import Proofs.BlsFpFromBytes64.Encoding
import Proofs.BlsXmd.ARMBytes
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.BlsXmd.ARM64 (Holds addr addr_add)
open Crypto.BlsFpFromBytes64 (inputAt octets representative)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsSimpleSwu (coordinates decode_encode)
open Crypto.Reference (ByteList)

variable {m n : Arm64.Memory} {base out : Address} {msg dst bytes : ByteArray}

theorem extracted (data : Holds m base bytes) (off : Nat) (bound : off + 64 ≤ bytes.size) :
    inputAt m (addr base off) = bytes.extract off (off+64) := by
  apply ByteArray.ext
  apply Array.ext
  · change (octets m (addr base off) 64).toArray.size = (bytes.extract off (off+64)).size
    simp only [octets, List.size_toArray,List.length_map,List.length_range,ByteArray.size_extract]
    omega
  · intro i hi hj
    have small : i < 64 := by
      change i < (octets m (addr base off) 64).toArray.size at hi
      simpa only [octets,List.size_toArray,List.length_map,List.length_range] using hi
    change (octets m (addr base off) 64).toArray[i]'hi = (bytes.extract off (off+64))[i]'hj
    simp only [octets,List.getElem_toArray,List.getElem_map,List.getElem_range,ByteArray.getElem_extract]
    apply UInt8.toBitVec_inj.mp
    change m.read8 (addr (addr base off) i) = _
    rw [addr_add]
    exact data ⟨off+i,by omega⟩

theorem xmd_bytes (v : ByteList) (start : v.offset = 24)
    (ref : BlsXmd.reference msg dst 256 = .ok v.bytes) (h : EncodedByteList m base v) :
    Holds m (addr base 24) (uniform msg dst) := by
  have eq : uniform msg dst = v.bytes :=
    Except.ok.inj ((BlsXmd.ethlib msg dst 256 (by decide)).symm.trans ref)
  rw [eq,← start]
  exact Holds.of_encoded h

theorem decoded_field (data : Holds m base (uniform msg dst)) (i : Fin 4)
    (h : (readWords n out).value = representative
      (BlsFpFromBytes64.reference (inputAt m (addr base (64*i.val))))) :
    (readWords n out).value = representative (field (uniform msg dst) (64*i.val)) := by
  rw [extracted data _ (by rw [uniform_size]; omega)] at h
  exact h

theorem read_parameter (i : Fin 2)
    (lo : (readWords m base).value = representative (field bytes (64*(i.val*2))))
    (hi : (readWords m (base + 48#64)).value = representative (field bytes (64*(i.val*2+1)))) :
    (readFp2 m base).values = fromFp2 (parameter bytes i) :=
  Prod.ext lo hi

theorem swu_value (u : Fp2) (input : (readFp2 m base).values = fromFp2 u) :
    BlsSimpleSwu.reference (readFp2 m base).values = (simpleSwu u).toOption.map coordinates := by
  rw [BlsSimpleSwu.reference,input,decode_encode]

theorem iso_value (a : Fp2 × Fp2)
    (r : pointValue n out = BlsIsoMapG2.referenceValue (coordinates a).1 (coordinates a).2) :
    BlsG2Mul.Holds n out (isoMapG2 a.1 a.2) := by
  simp only [BlsIsoMapG2.referenceValue,coordinates,decode_encode] at r
  exact r

theorem cofactor_value (a b : Fp2 × Fp2)
    (first : simpleSwu (parameter (uniform msg dst) 0) = .ok a)
    (second : simpleSwu (parameter (uniform msg dst) 1) = .ok b)
    (result : BlsG2Mul.Holds n out (BlsClearCofactor.reference (sum a b))) :
    status msg dst = 0 ∧ represents msg dst (BlsG2Double.decode (BlsG2Double.readPoint n out)) := by
  obtain ⟨eq,agrees⟩ := mapped _ _ _ _ first second
  have good := (reference_pair msg dst).trans eq
  refine ⟨?_,_,good,?_⟩
  · rw [status,good]; rfl
  · rw [result.decode_eq]; exact agrees

#print axioms extracted
#print axioms xmd_bytes
#print axioms decoded_field
#print axioms read_parameter
#print axioms swu_value
#print axioms iso_value
#print axioms cofactor_value

end Crypto.BlsHashToG2Point
