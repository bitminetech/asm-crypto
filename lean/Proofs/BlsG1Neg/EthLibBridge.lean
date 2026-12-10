import Proofs.BlsFpNeg.EthLibAdapter
import Reference.BlsG1Double

namespace Crypto.BlsG1Neg

open Crypto.BlsFp6Mul (fromFp fromFp_toFp)
open Crypto.BlsG1Double (decode coordinates)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

/-- Canonical 48-byte Montgomery limbs are the declared entry domain.  Zero Z
    denotes infinity; all other triples denote ordinary Jacobian coordinates. -/
def EntryDomain (p : Point) : Prop := Valid p

theorem ethlib_coordinates (p : Point) (valid : EntryDomain p) :
    coordinates (G1.neg (decode p)) = (ofLE p.x, Crypto.BlsFpNeg.reference p.y, ofLE p.z) := by
  unfold coordinates decode G1.neg
  simp only
  rw [fromFp_toFp, fromFp_toFp, Nat.mod_eq_of_lt valid.1,
      Nat.mod_eq_of_lt valid.2.2]
  exact congrArg (fun y => (ofLE p.x, y, ofLE p.z))
    (Crypto.BlsFpNeg.ethlib_agreement p.y valid.2.1)

theorem result_ethlib {input output : Point} (valid : EntryDomain input) (result : Result input output) :
    (ofLE output.x, ofLE output.y, ofLE output.z) = coordinates (G1.neg (decode input)) := by
  have agreement := ethlib_coordinates input valid
  have x := congrArg Prod.fst result
  have y := congrArg (fun p : FieldElement × Nat × FieldElement => p.2.1) result
  have z := congrArg (fun p : FieldElement × Nat × FieldElement => p.2.2) result
  change output.x = input.x at x
  change ofLE output.y = Crypto.BlsFpNeg.reference input.y at y
  change output.z = input.z at z
  rw [agreement, x, y, z]

/-- G1.neg preserves whether a Jacobian triple is infinity, including arbitrary
    canonical X and Y at Z = 0. -/
theorem infinity_preserved (p : Point) :
    (G1.neg (decode p)).z = (decode p).z := rfl

theorem ordinary_preserved (p : Point) (ordinary : (decode p).z ≠ 0) :
    (G1.neg (decode p)).z ≠ 0 := ordinary

#print axioms ordinary_preserved
#print axioms ethlib_coordinates
#print axioms result_ethlib
#print axioms infinity_preserved
end Crypto.BlsG1Neg
