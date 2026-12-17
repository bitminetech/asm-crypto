import Proofs.KzgG1Fft.Layout
import Reference.KzgFrCanonical
import Reference.BlsG1Add

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.BlsG1Double (readPoint pointValue point_value decode coordinates decode_coordinates onCurve)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.Kzg.BatchInverse (residue Stack Outside flip_disjoint)
open Crypto.Kzg.FrInverse (decodeValue encodeValue decode_encodeValue)
open EthLib.Cryptography.Bls (Fp Fr G1)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {m t : Arm64.Memory} {p q : Address} {a b : Region} {x y : Point} {r : Request} {f : Stack}

theorem scalar_result (eq : toLE 32 (residue t q) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue m p))) :
    residue t q = (decodeValue (residue m p)).val := by
  have input : residue m p < 256 ^ 32 := (Crypto.P256.ModAdd.ARM64.readLimbs m p).value_lt
  have output : residue t q < 256 ^ 32 := (Crypto.P256.ModAdd.ARM64.readLimbs t q).value_lt
  have h := congrArg ofLE eq
  rw [ofLE_toLE,Nat.mod_eq_of_lt output,Crypto.Kzg.FrCanonical.referenceBytes,
    ofLE_toLE,Nat.mod_eq_of_lt ((Crypto.Kzg.FrCanonical.decoded_lt _).trans (by decide)),
    Crypto.Kzg.FrInverse.decode,ofLE_toLE,Nat.mod_eq_of_lt input] at h
  exact h

private theorem negate_y (a : Fp) :
    fromFp (-a) = (Crypto.BlsFpNeg.modulus - fromFp a) % Crypto.BlsFpNeg.modulus := by
  have zero : fromFp (0 : Fp) = 0 := by decide
  have eq := congrArg Prod.fst (Crypto.BlsFp6Mul.fp2_sub ⟨0,0⟩ ⟨a,0⟩)
  change fromFp ((0 : Fp) - a) = Crypto.BlsFp2Mul.subtract (fromFp (0 : Fp)) (fromFp a) at eq
  simpa [zero,Crypto.BlsFp2Mul.subtract] using eq

theorem neg_result (valid : Crypto.BlsG1Neg.Valid (readPoint m p))
    (result : Crypto.BlsG1Neg.Result (readPoint m p) (readPoint t q)) :
    pointValue t q = coordinates (decode (readPoint m p)).neg := by
  have same := decode_coordinates (readPoint m p) valid
  have a := congrArg Prod.fst same
  have b := congrArg (fun u : Nat × Nat × Nat => u.2.1) same
  have c := congrArg (fun u : Nat × Nat × Nat => u.2.2) same
  simp only [coordinates] at a b c
  unfold Crypto.BlsG1Neg.Result Crypto.BlsG1Neg.reference at result
  simp only [Prod.mk.injEq] at result
  rw [point_value,coordinates,G1.neg,negate_y,a,b,c,result.1,result.2.1,result.2.2]
  rfl

theorem same_point (valid : a.Valid) (width : a.bytes = 144)
    (same : ∀ p, a.Contains p → t.cells p = m.cells p) :
    readPoint t a.base = readPoint m a.base := by
  apply point_of_bytes
  intro i hi
  have eq := same _ (caller_region_contains_offset _ valid i (by omega))
  simp only [Arm64.Memory.read8,eq]

structure HasPoint (m : Arm64.Memory) (a : Region) (x : Point) : Prop where
  canonical : Crypto.BlsG1Neg.Valid (readPoint m a.base)
  value : decode (readPoint m a.base) = x
  curve : onCurve x

theorem HasPoint.from_value (value : pointValue m a.base = coordinates x) (good : onCurve x) :
    HasPoint m a x :=
  ⟨(Crypto.BlsG1Mul.decoded_point value).1,(Crypto.BlsG1Mul.decoded_point value).2,good⟩

theorem HasPoint.move (h : HasPoint m a x) (eq : readPoint t a.base = readPoint m a.base) :
    HasPoint t a x := ⟨eq.symm ▸ h.canonical,by rw [eq,h.value],h.curve⟩

/-- In addition to the destination, a nested call may write its own stack. -/
def Frame (f : Stack) (a : Region) (m t : Arm64.Memory) : Prop :=
  ∀ p, ¬f.callee.Contains p → ¬a.Contains p → t.cells p = m.cells p

theorem Frame.other (h : Frame f b m t) (block : Block r f a 144) (sep : b.Disjoint a) :
    readPoint t a.base = readPoint m a.base :=
  same_point block.valid block.width (fun p hp =>
    h p (fun hit => block.above p ⟨hp,hit⟩) (fun hit => sep p ⟨hit,hp⟩))

theorem Frame.localOnly (h : Frame f b m t) (l : Layout r f)
    (inside : ∀ p, b.Contains p → f.area.Contains p) : Outside f.area m t :=
  fun p hp => h p (mt (l.child p) hp) (mt (inside p) hp)

#print axioms scalar_result
#print axioms neg_result
end Crypto.Kzg.G1Fft
