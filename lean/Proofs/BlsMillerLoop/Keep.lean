import Proofs.BlsMillerLoop.Point
import Proofs.BlsMillerLoop.Regions
import Proofs.BlsFp12Square.DataAgreement

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (readQ readP)
open Crypto.BlsFp6Neg (readFp6 readFp2)
open Crypto.BlsFp12Mul (fp6_bytes_agree)
open Crypto.BlsG2Double (pointValue)

def Unchanged (m n : Arm64.Memory) (a : Region) := ∀ x, a.Contains x → n.cells x = m.cells x

variable {m n u : Arm64.Memory} {p : Word} {r : Row} {a b : Region}

theorem Unchanged.refl (m : Arm64.Memory) (a : Region) : Unchanged m m a := fun _ _ => rfl

theorem Unchanged.trans (h : Unchanged m n a) (k : Unchanged n u a) : Unchanged m u a :=
  fun x hx => (k x hx).trans (h x hx)

theorem Unchanged.sub (h : Unchanged m n a) (inside : ∀ x, b.Contains x → a.Contains x) :
    Unchanged m n b := fun x hit => h x (inside x hit)

def extractPair (c : BlsFp6Neg.Coefficients) : Pair :=
  ⟨⟨c.c0.bytes,c.c1.bytes⟩,⟨c.c2.bytes.c0,c.c2.bytes.c1⟩⟩

theorem extract_read (m : Arm64.Memory) (p : Word) :
    extractPair (readFp6 m p) = readPair m p := by
  unfold readFp6 BlsFp6Neg.gatherFp6 BlsFp6Neg.coefficientRegion
  simp only [show BlsFp6Neg.coefficientOffset 0 = 0#64 by rfl,BitVec.add_zero]
  rfl

theorem Unchanged.pair (h : Unchanged m n (source p)) (v : (source p).Valid) :
    readPair n p = readPair m p := by
  rw [← extract_read,← extract_read,fp6_bytes_agree n m v h]

theorem Unchanged.value (h : Unchanged m n (source p)) (v : (source p).Valid) :
    pointValue n p = pointValue m p := by
  rw [← view_six,← view_six,fp6_bytes_agree n m v h]

theorem Stored.keep (h : Stored m p r) (v : (record p).Valid) (k : Unchanged m n (record p)) :
    Stored n p r := by
  have a : Unchanged m n (source p) := k.sub fun _ => source_inside
  have b : Unchanged m n (source (p+288#64)) := k.sub fun _ => target_inside v
  exact ⟨(a.pair (source_valid v)).trans h.pair,h.valid,(b.value (target_valid v)).trans h.point⟩

theorem Acc.keep {f : Fp12} (h : Acc m p f) (v : (record p).Valid) (k : Unchanged m n (record p)) :
    Acc n p f := (BlsFp12Square.values_agree v k).trans h

theorem HasLine.keep {s : Step} (h : HasLine m p s) (v : (source p).Valid) (k : Unchanged m n (source p)) :
    HasLine n p s := (k.value v).trans h

#print axioms Unchanged.refl
#print axioms Unchanged.trans
#print axioms Unchanged.sub
#print axioms extract_read
#print axioms Unchanged.pair
#print axioms Unchanged.value
#print axioms Stored.keep
#print axioms Acc.keep
#print axioms HasLine.keep

end Crypto.BlsMillerLoop
