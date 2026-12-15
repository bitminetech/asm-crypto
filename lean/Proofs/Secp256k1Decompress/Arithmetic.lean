import Reference.Secp256k1Decompress
import Proofs.Secp256k1LiftX.Arithmetic
import Proofs.Secp256k1PublicKey.Compressed

namespace Crypto.Secp256k1.Decompress

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1.PublicKey (scaled v radix scale Rep)

set_option maxRecDepth 20000

private theorem field_scaled (x : Fp) : PointAdd.field (scaled x.val) = x * radix := by
  apply Fin.ext
  change (scaled x.val).raw.val = x.val * (2^256 % Fp.modulus) % Fp.modulus
  rw [LiftX.scaled_eq, Nat.mul_mod_mod]
  rfl

theorem project_rep (x y : Fp) : Rep (LiftX.project x y) (.affine x y) := by
  have unit : v (scaled 1) = 1 := by decide +kernel
  have vr : Fp.toZMod radix * scale = 1 := by decide +kernel
  change v (scaled 1) ≠ 0 ∧ v (scaled x.val) = Fp.toZMod x * v (scaled 1) ∧
    v (scaled y.val) = Fp.toZMod y * v (scaled 1)
  rw [unit]
  refine ⟨one_ne_zero, ?_, ?_⟩ <;> simp only [v, field_scaled, map_mul, mul_assoc, vr]

def coordinates (p : PointMul.Point) := PointAffine.reference ⟨p.x, p.y, p.z⟩

theorem reference_eq (input : Vector UInt8 33) :
    reference input = (LiftX.lift input).map (fun p => encode (coordinates p)) := by
  unfold reference LiftX.lift LiftX.peer
  cases (Point.decode ⟨input.toArray⟩).toOption with
  | none => rfl
  | some p =>
    cases p with
    | infinity => rfl
    | affine x y =>
      exact congrArg (fun c => some (encode c)) (PublicKey.affine_reference (project_rep x y)).symm

end Crypto.Secp256k1.Decompress
