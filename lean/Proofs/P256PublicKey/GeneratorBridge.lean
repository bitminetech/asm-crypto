import Proofs.P256PointMul.EthLibBridge
import Proofs.P256PublicKey.EthLibAccepted
import Mathlib.GroupTheory.OrderOfElement

namespace Crypto.P256.PublicKey
open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Fn Montgomery Point)
open Crypto.P256.PointMul
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem generator_eq_ethlib : PointAdd.ethlibPoint generator = Point.generator := by decide +kernel

theorem generator_valid : PointAdd.validPoint generator := by
  constructor
  · change (PointAdd.ethlibPoint generator).isOnCurve = true
    rw [generator_eq_ethlib]
    decide +kernel
  · intro hz
    have nonzero : Montgomery.toFin generator.z ≠ 0 := by decide +kernel
    exact (nonzero hz).elim

theorem generator_order : Point.mulBits 256 Fn.modulus Point.generator = Point.infinity := by decide +kernel

theorem generator_not_infinity : Point.generator ≠ Point.infinity := by decide +kernel

theorem group_generator_nonzero : toGroup generator ≠ 0 := by
  intro h
  have a : Point.generator.isOnCurve = true := by decide +kernel
  have b : Point.infinity.isOnCurve = true := rfl
  have eq := (ShortWeierstrass.Point.toPoint_inj embedding a b).mp ?_
  · exact generator_not_infinity eq
  · have h' := h
    unfold toGroup at h'
    rw [generator_eq_ethlib] at h'
    exact h'

theorem group_generator_order : Fn.modulus • toGroup generator = 0 := by
  have he := reference_eq_ethlib_mulBits Fn.modulus generator generator_valid (by decide +kernel)
  rw [generator_eq_ethlib, generator_order] at he
  have hg : toGroup (PointMul.reference Fn.modulus generator) = 0 := by
    unfold toGroup
    rw [he]
    rfl
  rw [toGroup_reference_mod _ _ generator_valid, Nat.mod_eq_of_lt (by decide +kernel)] at hg
  exact hg

theorem group_generator_addOrder : addOrderOf (toGroup generator) = Fn.modulus := by
  exact addOrderOf_eq_prime group_generator_order group_generator_nonzero

theorem accepted_group_nonzero (scalar : Nat) (h : 0 < scalar ∧ scalar < Fn.modulus) :
    scalar • toGroup generator ≠ 0 := by
  intro zero
  have div : addOrderOf (toGroup generator) ∣ scalar := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rw [group_generator_addOrder] at div
  exact (Nat.not_dvd_of_pos_of_lt h.1 h.2) div

theorem local_generator_mul_eq (scalar : Nat) (h : scalar < Fn.modulus) :
    PointAdd.ethlibPoint (PointMul.reference scalar generator) = Point.mul ⟨scalar, h⟩ Point.generator := by
  simpa [generator_eq_ethlib] using reference_eq_ethlib_mul ⟨scalar, h⟩ generator generator_valid

theorem local_generator_mul_ne_infinity (scalar : Nat) (h : 0 < scalar ∧ scalar < Fn.modulus) :
    PointAdd.ethlibPoint (PointMul.reference scalar generator) ≠ Point.infinity := by
  intro same
  have hg : toGroup (PointMul.reference scalar generator) = 0 := by
    change ShortWeierstrass.Point.toPoint _ _ Fp.toZMod (PointAdd.ethlibPoint (PointMul.reference scalar generator)) = 0
    rw [same]
    rfl
  rw [toGroup_reference_mod _ _ generator_valid, Nat.mod_eq_of_lt (lt_trans h.2 (by decide +kernel))] at hg
  exact accepted_group_nonzero scalar h hg

theorem derive_eq_ethlib (scalar : Nat) :
    (derive scalar).map (fun bytes => ByteArray.mk bytes.toArray) = ethlibDerive scalar := by
  cases accepted : valid scalar with
  | false =>
    have rejected : ¬ (0 < scalar ∧ scalar < Fn.modulus) := by
      intro h
      have yes := (valid_iff_ethlib scalar).mpr h
      rw [accepted] at yes
      contradiction
    simp [derive, accepted, ethlibDerive, rejected]
  | true =>
    have h := (valid_iff_ethlib scalar).mp accepted
    let q := PointMul.reference scalar generator
    have point : ethlibPointFromHomogeneous ⟨q.x, q.y, q.z⟩ = Point.mul ⟨scalar, h.2⟩ Point.generator := by
      change PointAdd.ethlibPoint q = _
      exact local_generator_mul_eq scalar h.2
    have finite : Montgomery.toFin q.z ≠ 0 := by
      apply finite_of_point_ne_infinity ⟨q.x, q.y, q.z⟩ point
      rw [← point]
      change PointAdd.ethlibPoint q ≠ Point.infinity
      exact local_generator_mul_ne_infinity scalar h
    exact accepted_eq_ethlib scalar accepted finite point

theorem reference_eq_ethlib (privateKey : Vector UInt8 32) :
    (reference privateKey).map (fun bytes => ByteArray.mk bytes.toArray) = ethlibReference privateKey :=
  derive_eq_ethlib (EthLib.Base.ByteOrder.ofBE privateKey.toList)

/-- Byte-level output relation for the pinned upstream derivation. -/
def ethlibOutput (scalar : Nat) (read : Fin 65 → BitVec 8) (unchanged : Prop) : Prop :=
  match ethlibDerive scalar with
  | none => unchanged
  | some encoded => ∃ bytes : Vector UInt8 65, ByteArray.mk bytes.toArray = encoded ∧
      ∀ i, read i = (bytes.get i).toBitVec

theorem ethlibOutput_of_local (scalar : Nat) (read : Fin 65 → BitVec 8) (unchanged : Prop)
    (localOutput : match derive scalar with
      | none => unchanged
      | some bytes => ∀ i, read i = (bytes.get i).toBitVec) :
    ethlibOutput scalar read unchanged := by
  have bridge := derive_eq_ethlib scalar
  cases h : derive scalar with
  | none =>
    rw [h] at bridge localOutput
    simp only [Option.map_none] at bridge
    unfold ethlibOutput
    rw [← bridge]
    exact localOutput
  | some bytes =>
    rw [h] at bridge localOutput
    simp only [Option.map_some] at bridge
    unfold ethlibOutput
    rw [← bridge]
    exact ⟨bytes, rfl, localOutput⟩

end Crypto.P256.PublicKey
