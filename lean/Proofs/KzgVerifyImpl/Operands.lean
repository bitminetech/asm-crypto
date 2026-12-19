import Proofs.KzgVerifyImpl.Packet
import Proofs.BlsCoreVerifyPoint.Store
import Proofs.ModularAdd.ARMMemory
import Proofs.X25519Add.ARM64Serial
import Proofs.X25519Add.FieldLayout

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Add.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsPairingCheck (keep_word)

def field (m : Arm64.Memory) (p : Word) := toLE 32 (readLimbs m p).value

structure ScalarAt (m : Arm64.Memory) (p : Word) (x : Fr) : Prop where
  canonical : KzgFrNeg.Valid (field m p)
  decoded : FrInverse.decode (field m p) = x

structure Operands (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  setup : BlsG2Mul.Holds m l.setup a.setup
  commitment : Holds m l.area a.commitment
  proof : Holds m l.proof a.proof
  z : ScalarAt m l.z a.z
  y : ScalarAt m l.y a.y
  setupCurve : BlsG2Double.onCurve a.setup
  commitmentCurve : BlsG1Double.onCurve a.commitment
  proofCurve : BlsG1Double.onCurve a.proof

variable {m n u : Arm64.Memory} {p t k : Word} {x : Fr} {g : G1 Fp}

theorem field_words (m : Arm64.Memory) (p : Word) :
    (readWords m p).bytes = field m p := by
  rw [← EthLib.Base.ByteOrder.toLE_ofLE (readWords m p).bytes,Crypto.X25519.Add.ofLE_words]
  rfl

theorem field_value (m : Arm64.Memory) (p : Word) :
    ofLE (field m p) = (readLimbs m p).value := by
  rw [field,ofLE_toLE,Nat.mod_eq_of_lt]
  exact (readLimbs m p).value_lt

theorem scalar_result (a : ScalarAt m p x)
    (neg : KzgFrNeg.Result (readWords m p).bytes (readWords n t).bytes)
    (canon : field u k = FrCanonical.referenceBytes (field n t)) :
    (readLimbs u k).value = (-x).val := by
  rw [field_words,field_words] at neg
  rw [← field_value,canon,scalar neg,a.decoded]

theorem Holds.preserve (h : Holds m p g) (v : (BlsG1Double.pointRegion p).Valid)
    (d : Unchanged m n (BlsG1Double.pointRegion p)) : Holds n p g := by
  unfold Holds at *
  rw [BlsG1Double.point_value,BlsCoreVerifyPoint.keep_g1 v d,← BlsG1Double.point_value]
  exact h

theorem field_kept (v : (⟨p,32⟩ : Crypto.Baseline.Region).Valid)
    (d : Unchanged m n ⟨p,32⟩) : field n p = field m p := by
  have word (i : Nat) (hi : i + 8 ≤ 32) :
      n.read64 (p + BitVec.ofNat 64 i) = m.read64 (p + BitVec.ofNat 64 i) :=
    keep_word (d.sub (slice_inside ⟨p,32⟩ i 8 v hi (by decide)))
      (slice_valid ⟨p,32⟩ i 8 v hi (by decide))
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at first
  simp only [field,readLimbs,first,word 8 (by decide),word 16 (by decide),word 24 (by decide)]

#print axioms field_words
#print axioms field_value
#print axioms scalar_result
#print axioms Holds.preserve
#print axioms field_kept

end Crypto.Kzg.VerifyImpl
