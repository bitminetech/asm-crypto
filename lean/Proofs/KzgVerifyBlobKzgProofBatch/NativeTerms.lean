import Proofs.KzgVerifyBlobKzgProofBatch.Packet

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint)

/-- The scalar multiplier has a different addition chain from EthLib.
Retain its exact Jacobian triples until the pairing comparison. -/
def delta (p : Point) (y : Fr) :=
  G1.add p (Crypto.BlsG1Mul.reference (-y).val G1.generator)

def nativeTerms (l : Linear) (a : Batch) : Array Point × Array Fr :=
  match l with
  | .differences => (Array.zipWith delta a.2.1 a.2.2.2.1,(terms l a).2)
  | _ => terms l a

def nativeSum (l : Linear) (a : Batch) := combine (nativeTerms l a).1 (nativeTerms l a).2

theorem native_size {n : Nat} {a : Batch} (l : Linear) (aligned : Aligned n a) :
    (nativeTerms l a).1.size = n ∧ (nativeTerms l a).2.size = n := by
  cases l
  · exact terms_size .proofs aligned
  · exact terms_size .products aligned
  · refine ⟨?_,(terms_size .differences aligned).2⟩
    simp [nativeTerms,aligned.2.1,aligned.2.2.2.1]

theorem native_result {l : Linear} {a : Batch} {r : Region} {n : Nat}
    {m t : Arm64.Memory} {code : Address}
    (h : Linear.Stored l r n m (nativeTerms l a).1 (nativeTerms l a).2)
    (done : (l.request r n).Result m t code) :
    code = 0 ∧ HasPoint t (slot r l.result 144) (nativeSum l a) :=
  h.result done

#print axioms native_size
#print axioms native_result

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
