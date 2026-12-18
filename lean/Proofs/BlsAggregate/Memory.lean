import Proofs.BlsAggregate.Placement
import Proofs.BlsG2Uncompress.InfinityFrame
import Proofs.BlsG2Uncompress.FieldValues
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace Crypto.BlsAggregate

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue coordinates readPoint point_value)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Uncompress (encodePoint coordinate_value infinity_point infinityStores infinity_value
  infinity_stores_outside bytes_of_values)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)

def literal (m : Arm64.Memory) (one : Word) :=
  (readWords m one).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus)

variable {m n : Arm64.Memory} {p one : Word} {q : G2}

theorem holds_iff : Holds m p q ↔ readPoint m p = encodePoint q := by
  constructor
  · intro h
    have xy := Prod.mk.inj h
    have yz := Prod.mk.inj xy.2
    unfold readPoint
    rw [bytes_of_values xy.1,bytes_of_values yz.1,bytes_of_values yz.2]
    rfl
  · intro h
    rw [Holds,point_value,h]
    simp only [encodePoint,coordinate_value,coordinates]

theorem exact_point (v : Holds m p q) : BlsG2Neg.Valid (readPoint m p) := by
  rw [holds_iff.mp v]
  exact BlsG2Uncompress.canonical q

theorem compress (v : Holds m p q) :
    BlsG2Compress.reference (readPoint m p) = pointToSignature q := by
  rw [holds_iff.mp v,compression]

theorem installed {f : Stack} {h : Header} {dest pool : Region} (place : Placement f h dest pool)
    (lit : literal m pool.base) :
    Holds (infinityStores m f.low pool.base) f.low G1.zero := by
  rw [holds_iff,infinity_point]
  exact infinity_value m _ _ place.acc.1 place.poolValid (fun p hit => place.acc.2 p ⟨hit.2,hit.1⟩) lit

theorem installed_outside {f : Stack} {h : Header} {dest pool : Region} (place : Placement f h dest pool)
    (x : Word) (away : ¬f.workspace.Contains x) :
    (infinityStores m f.low pool.base).cells x = m.cells x := by
  apply infinity_stores_outside m _ _ x place.acc.1
  intro hit
  apply away
  apply place.good.buffer_inside false
  rw [Stack.buffer_eq]
  exact hit

theorem accepted {b : BLSSignature} (ok : G2.uncompress b = .ok q)
    (val : some (readPoint m p) = BlsG2Uncompress.reference b) : Holds m p q := by
  rw [decoded b q ok] at val
  exact holds_iff.mpr (Option.some.inj val)

theorem advance {f : Stack} {right : Bool} {acc : G2}
    (a : Holds m (f.address right) acc) (b : Holds m (f.low + 288#64) q)
    (v : pointValue n (f.address (!right)) =
      BlsG2Add.reference (readPoint m (f.address right)) (readPoint m (f.low + 288#64))) :
    Holds n (f.address (!right)) (G1.add acc q) := a.add b v

#print axioms holds_iff
#print axioms exact_point
#print axioms compress
#print axioms installed
#print axioms installed_outside
#print axioms accepted
#print axioms advance

end Crypto.BlsAggregate
