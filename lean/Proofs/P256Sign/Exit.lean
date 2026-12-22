import Proofs.P256Sign.Pick
import Proofs.P256Sign.Nonce

namespace Crypto.P256.Sign
open EthLib.Cryptography.Secp256r1 (Fn Fp Point)
open EthLib.Cryptography.Rfc6979 (NonceState int2octets)
open Crypto.P256.ModAdd (Words subLimbs subLimbs_value)
open Crypto.P256.PublicKey (orderWords orderWords_value)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] generatorX scalarCalls Point.mul

/-- Unselected slots can contain arbitrary old stack data. -/
def Slots.Bounded (a : Slots) : Prop :=
  a.full = true → a.x.toNat < Fp.modulus ∧ a.s.toNat < order

theorem draw_bounded (d e : Fn) (t : Nat) : (draw d e t).Bounded := by
  have hx : generatorX (operand t) < Fp.modulus := by
    rw [generatorX_eq _ (operand_bounds t).1]
    cases Point.mul (operand t) Point.generator with
    | infinity => decide +kernel
    | affine x _ => exact x.isLt
  have hs : scalarCalls (generatorX (operand t) % order) d.val e.val (operand t).val < order := by
    unfold scalarCalls
    exact product_lt _ _
  intro _
  simp only [draw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans hx
    (by decide +kernel : Fp.modulus < 2^256)),Nat.mod_eq_of_lt (Nat.lt_trans hs
    (by decide +kernel : order < 2^256))]
  exact ⟨hx,hs⟩

theorem Slots.Bounded.merge {a b : Slots} (ha : a.Bounded) (hb : b.Bounded) :
    (a.merge b).Bounded := by
  by_cases full : a.full = true
  · simpa [Slots.merge,selectWord_eq,Slots.Bounded,full] using ha full
  · by_cases winner : b.full = true
    · simpa [Slots.merge,selectWord_eq,Slots.Bounded,full,winner] using hb winner
    · simp [Slots.Bounded,Slots.merge,full,winner]

theorem rounds_bounded (d e : Fn) (n : Nat) (state : NonceState) (a : Slots) (ha : a.Bounded) :
    (rounds d e n state a).2.Bounded := by
  induction n generalizing state a with
  | zero => exact ha
  | succ n ih =>
    rw [rounds]
    exact ih _ _ (ha.merge (draw_bounded d e _))

theorem exit_result (a : Slots) (ha : a.Bounded) (x s : Words)
    (rx : x.value = a.x.toNat) (rs : s.value = a.s.toNat) :
    let r := finish a.value
    r.status = (if a.full then 0 else 22) ∧
    r.output = (if a.full then
      some (int2octets (reduceOrder x).value ++ int2octets s.value) else none) := by
  by_cases full : a.full = true
  · obtain ⟨hx,hs⟩ := ha full
    have xv : (Fin.ofNat Fp.modulus a.x.toNat).val = x.value :=
      (Nat.mod_eq_of_lt hx).trans rx.symm
    have sv : (Fin.ofNat Fn.modulus a.s.toNat).val = s.value :=
      (Nat.mod_eq_of_lt hs).trans rs.symm
    simp only [Slots.value,full,if_true,finish,Result.status,Result.output,xv,sv,reduceOrder_value]
    exact ⟨trivial,rfl⟩
  · simp [Slots.value,full,finish,Result.status,Result.output]

theorem exit_public (a b : Slots)
    (sameStatus : (finish a.value).status = (finish b.value).status) : a.full = b.full := by
  cases x : a.full <;> cases y : b.full <;>
    simp [Slots.value,x,y,finish,Result.status] at sameStatus ⊢

end Crypto.P256.Sign
