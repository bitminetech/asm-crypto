import Proofs.KzgVerifyCellKzgProofBatch.ScaleLocations
import Proofs.KzgFrPow.Canonical
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words residue slot scalar_same)
open FrInverse (encodeValue encoded_canonical)
open Table (Room)
open CellRow (make)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

variable {m t : Arm64.Memory} {a b : Fr} {p q out : Address}

theorem encoded (a : Fr) : ofLE (toLE 32 (encodeValue a)) = encodeValue a := by
  rw [ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical a).trans (by decide))]

theorem pow64 (a : Fr) : Fr.powNat a 64 = a ^ (Fr.ofNat 64) := by
  change _ = Fr.powNat a (Fr.ofNat 64).val
  rw [show (Fr.ofNat 64).val = 64 by decide +kernel]

theorem raised (base : residue m p = encodeValue a) (exp : residue m q = 64)
    (value : toLE 32 (residue t out) =
      FrPow.referenceBytes (toLE 32 (residue m p)) (toLE 32 (residue m q))) :
    residue t out = encodeValue (a ^ (Fr.ofNat 64)) := by
  have exp64 : ofLE (toLE 32 64) = 64 := by rw [ofLE_toLE]
  rw [base,exp,FrPow.referenceBytes,FrInverse.decode,encoded,FrInverse.decode_encodeValue,
    FrPow.exponentValue,exp64,pow64,FrInverse.encode] at value
  have answer := congrArg ofLE value
  have fits : residue t out < 256^32 := (Crypto.P256.ModAdd.ARM64.readLimbs t out).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt fits,encoded] at answer
  exact answer

theorem multiplied (left : residue m p = encodeValue a) (right : residue m q = encodeValue b)
    (z : Fft.LeafResult FrMul.referenceBytes m t p q out) : residue t out = encodeValue (a * b) := by
  have eq := z.value
  rw [left,right] at eq
  have answer := congrArg ofLE (eq.trans (Fft.Field.answer .mul (encoded _) (encoded _)))
  have fits : residue t out < 256^32 := (Crypto.P256.ModAdd.ARM64.readLimbs t out).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt fits,encoded] at answer
  exact answer

#print axioms encoded
#print axioms pow64
#print axioms raised
#print axioms multiplied
end Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
