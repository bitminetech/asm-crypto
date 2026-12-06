import Proofs.BlsG2Add.Plan
import Proofs.BlsG1Add.Select

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Add

open Crypto.BlsG2Neg (Point Valid)
open Crypto.BlsG2Double (Coordinates Pair coordinates decode representative zero_predicate)
open Crypto.BlsFp6Mul (fromFp2 fromFp)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2)

def pairZero (a : Pair) : Bool := a.1 == 0 && a.2 == 0

def pairEqual (a b : Pair) : Bool := a.1 == b.1 && a.2 == b.2

def infinity : Coordinates := ((2^384 % modulus,0),(2^384 % modulus,0),(0,0))

theorem pair_equal (a b : Fp2) : FieldOps.beq a b = pairEqual (fromFp2 a) (fromFp2 b) := by
  change (a.c0.beq b.c0 && a.c1.beq b.c1) = ((fromFp a.c0 == fromFp b.c0) && (fromFp a.c1 == fromFp b.c1))
  exact congrArg₂ (· && ·) (BlsG1Add.equality_predicate a.c0 b.c0) (BlsG1Add.equality_predicate a.c1 b.c1)

theorem infinity_coordinates : coordinates (G1.zero : G2) = infinity := by decide +kernel

def nativeCoordinates (p : Point) : Coordinates :=
  (representative p.x,representative p.y,representative p.z)

def select (pZero qZero sameX sameY : Bool) (p q doubled genericResult : Coordinates) : Coordinates :=
  if pZero then q
  else if qZero then p
  else if sameX then if sameY then doubled else infinity
  else genericResult

theorem reference_selected (p q : Point) (validP : Valid p) (validQ : Valid q) :
    reference p q =
      select (pairZero (representative p.z)) (pairZero (representative q.z))
        (pairEqual (fromFp2 (project (decode p) (decode q)).u1) (fromFp2 (project (decode p) (decode q)).u2))
        (pairEqual (fromFp2 (project (decode p) (decode q)).s1) (fromFp2 (project (decode p) (decode q)).s2))
        (nativeCoordinates p) (nativeCoordinates q) (BlsG2Double.reference p)
        (coordinates (polynomial (decode p) (decode q))) := by
  unfold reference
  rw [selected_formula,zero_predicate,zero_predicate,pair_equal,pair_equal]
  rw [show fromFp2 (decode p).z = representative p.z from BlsG2Double.coordinate_roundtrip _ validP.2.2,
    show fromFp2 (decode q).z = representative q.z from BlsG2Double.coordinate_roundtrip _ validQ.2.2]
  unfold pairZero select nativeCoordinates
  split
  · exact BlsG2Double.decode_coordinates q validQ
  · split
    · exact BlsG2Double.decode_coordinates p validP
    · split
      · split
        · rfl
        · exact infinity_coordinates
      · rfl

abbrev mask := BlsG1Add.mask

def chooseWord (choose : Bool) (left right : BitVec 64) : BitVec 64 :=
  left ^^^ ((right ^^^ left) &&& mask choose)

theorem chooseWord_eq (choose : Bool) (left right : BitVec 64) :
    chooseWord choose left right = if choose then right else left := by
  simpa only [chooseWord,BitVec.xor_comm right left] using BlsG1Add.mask_select choose left right

def selectedWord (pZero qZero sameX sameY : Bool) (p q doubled genericResult infinite : BitVec 64) : BitVec 64 :=
  chooseWord pZero (chooseWord qZero (chooseWord (!sameX) (chooseWord sameY infinite doubled) genericResult) p) q

theorem selectedWord_eq (pZero qZero sameX sameY : Bool) (p q doubled genericResult infinite : BitVec 64) :
    selectedWord pZero qZero sameX sameY p q doubled genericResult infinite =
    if pZero then q else if qZero then p
    else if sameX then if sameY then doubled else infinite else genericResult := by
  cases sameX <;> simp [selectedWord,chooseWord_eq]

end Crypto.BlsG2Add
