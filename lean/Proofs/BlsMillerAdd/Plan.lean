import Proofs.BlsMiller.Plan
import Proofs.BlsMillerAdd.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

namespace Crypto.BlsMillerAdd

open BlsMiller
open BlsFp6Mul (fromFp fromFp2)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

def stages : List Stage :=
  [ ⟨.square, .z, .z, .w3⟩, ⟨.mul, .qy, .w3, .w6⟩,
    ⟨.mul, .w6, .z, .w0⟩, ⟨.sub, .w0, .y, .w4⟩,
    ⟨.mul, .qx, .w3, .w6⟩, ⟨.sub, .w6, .x, .w0⟩,
    ⟨.mul, .w0, .z, .w5⟩, ⟨.mul, .w4, .qx, .w0⟩,
    ⟨.mul, .w5, .qy, .w6⟩, ⟨.sub, .w0, .w6, .c0⟩,
    ⟨.scaleX, .w4, .w4, .w1⟩, ⟨.neg, .w1, .w1, .c2⟩,
    ⟨.scaleY, .w5, .w5, .c3⟩ ]

theorem disjoint_and_initialized :
    check stages (initialized true) (fun _ => true) = true := by decide +kernel

theorem line_plan (t : G2) (xq yq : Fp2) (xp yp : Fp) :
    (execute (residue (fromFp xp) (fromFp yp)) stages (encode (before t (some (xq, yq))))).bind readLine =
      some (chord t xq yq xp yp).native.line := by
  rw [map_plan]
  rfl

theorem point_unchanged (t : G2) (xq yq : Fp2) (xp yp : Fp) :
    (execute (residue (fromFp xp) (fromFp yp)) stages (encode (before t (some (xq, yq))))).bind
      (readState .z) = some (BlsG2Double.coordinates t) := by
  rw [map_plan]
  rfl

#print axioms disjoint_and_initialized
#print axioms line_plan
#print axioms point_unchanged

end Crypto.BlsMillerAdd
