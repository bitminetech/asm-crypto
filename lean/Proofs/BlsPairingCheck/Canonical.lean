import Proofs.BlsPairingCheck.Scan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open EthLib.Base.ByteOrder (toLE ofLE toLE_ofLE)
open Crypto.BlsFp6Mul (toFp fromFp fromFp_toFp toFp2)
open Crypto.BlsMiller (G1Xy G2Xy)
open Crypto.BlsG2Double (representative)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp2Add (Element)

def encode (a : Fp) := toLE 48 (fromFp a)
def encode2 (a : Fp2) : Element := ⟨encode a.c0,encode a.c1⟩
def affineP (p : Fp × Fp) : G1Xy := ⟨encode p.1,encode p.2⟩
def affineQ (q : Fp2 × Fp2) : G2Xy := ⟨encode2 q.1,encode2 q.2⟩

/-- The unique packed input for a finite pair, independent of discarded T bytes. -/
def pack (x : Pair) : BlsMillerLoop.Pair := ⟨affineQ x.decode.2.toAffine,affineP x.decode.1.toAffine⟩

theorem roundtrip (a : FieldElement) (v : BlsFpNeg.Valid a) : encode (toFp (ofLE a)) = a := by
  rw [encode,fromFp_toFp,Nat.mod_eq_of_lt v,toLE_ofLE]

theorem roundtrip2 (a : Element) (v : BlsG2Neg.ValidCoordinate a) :
    encode2 (toFp2 (representative a)) = a := by
  simp only [encode2,toFp2,representative,roundtrip a.c0 v.1,roundtrip a.c1 v.2]

theorem Prepared.canonical {x : Pair} {y : BlsMillerLoop.Pair}
    (h : Prepared x y) (v : y.Valid) : pack x = y := by
  rw [pack,← h.right,← h.left]
  simp only [affineQ,affineP,G1Xy.decode,G2Xy.decode,roundtrip2 _ v.qx,roundtrip2 _ v.qy,
    roundtrip _ v.px,roundtrip _ v.py]

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {a : Fp12} {answer : Bool}
  {xs : List Pair} {x : Pair} {ys : List BlsMillerLoop.Pair}

theorem Scan.pack_next (h : Scan l answer (x :: xs) m a ys) (v : Frame l s)
    (finite : x.skip = false) (room : ys.length < 4) (written : Packed l s ys.length m n)
    (p : G1Result n (l.row ys.length) x) (q : G2Result n (l.row ys.length) x) :
    Scan l answer xs n a (ys ++ [pack x]) := by
  obtain ⟨y,prep,next⟩ := h.extend v finite room written p q
  have valid : y.Valid := by
    have e := next.entries ys.length (by simp)
    simpa using e.2
  rw [prep.canonical valid]
  exact next

#print axioms roundtrip
#print axioms roundtrip2
#print axioms Prepared.canonical
#print axioms Scan.pack_next

end Crypto.BlsPairingCheck
