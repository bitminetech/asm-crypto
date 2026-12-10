import Proofs.BlsG1Mul.Scalar
import Proofs.BlsG1Double.Representation

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Mul

open Crypto.BlsG1Double (readPoint pointValue point_value decode coordinates decode_coordinates)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Base.ByteOrder (ofLE)

theorem fromFp_injective : Function.Injective fromFp := by
  intro a b same
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have fibres : a = b := EthLib.Cryptography.Montgomery.Limbs.val_injective same
      cases fibres
      rfl

private theorem map_coordinates_injective {F : Type} (f : F → Nat) (inj : Function.Injective f)
    {p q : G1 F} (same : (f p.x,f p.y,f p.z) = (f q.x,f q.y,f q.z)) : p = q := by
  have x := inj (congrArg (fun c : Nat × Nat × Nat => c.1) same)
  have y := inj (congrArg (fun c : Nat × Nat × Nat => c.2.1) same)
  have z := inj (congrArg (fun c : Nat × Nat × Nat => c.2.2) same)
  cases p
  cases q
  cases x
  cases y
  cases z
  rfl

theorem coordinates_injective : Function.Injective (coordinates : G1 Fp → Nat × Nat × Nat) :=
  fun _ _ => map_coordinates_injective fromFp fromFp_injective

private theorem canonical_from_tuple {X Y Z u v w : Nat} (same : (X,Y,Z) = (u,v,w))
    (ux : u < modulus) (vy : v < modulus) (wz : w < modulus) : X < modulus ∧ Y < modulus ∧ Z < modulus := by
  cases Prod.mk.inj same with
  | intro xu middle =>
    cases Prod.mk.inj middle with
    | intro yv zw => exact ⟨xu.symm ▸ ux,yv.symm ▸ vy,zw.symm ▸ wz⟩

theorem decoded_point {m : Arm64.Memory} {address : BitVec 64} {p : G1 Fp}
    (same : pointValue m address = coordinates p) :
    BlsG1Neg.Valid (readPoint m address) ∧ decode (readPoint m address) = p := by
  let q := readPoint m address
  have original : (ofLE q.x,ofLE q.y,ofLE q.z) = coordinates p := (point_value m address).symm.trans same
  have represented : (ofLE q.x,ofLE q.y,ofLE q.z) = (fromFp p.x,fromFp p.y,fromFp p.z) := original
  have valid : BlsG1Neg.Valid q := canonical_from_tuple represented p.x.lt p.y.lt p.z.lt
  exact ⟨valid,coordinates_injective ((decode_coordinates q valid).trans original)⟩

#print axioms decoded_point
end Crypto.BlsG1Mul
