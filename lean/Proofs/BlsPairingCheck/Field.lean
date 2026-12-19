import Proofs.BlsPairingCheck.Balance
import Proofs.BlsMillerLoop.Copy
import Reference.BlsFp12ConjugateEthLib
import Reference.BlsFinalExponentiation

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] BlsFp12Mul.fromFp12 BlsFp12Mul.element BlsFp12Mul.values

open Crypto.BlsMillerLoop (Acc)
open Crypto.BlsFp12Mul (values fromFp12 element fromFp6_injective)
open Crypto.BlsFp12CyclotomicPow (oneValue montgomery_one)
open Crypto.Poly1305 (Word)

variable {a b : Word} {m n : Arm64.Memory} {f g : Fp12} {xs : List BlsMillerLoop.Pair}

theorem conjugated (h : Acc m a f)
    (r : values n b = BlsFp12Conjugate.ethlibReference (element m a)) :
    Acc n b f.conjugate := by
  unfold BlsFp12Conjugate.ethlibReference at r
  rw [h.decode] at r
  exact r

theorem multiplied {dst : Word} (h : Acc m a f) (g' : Acc m b g)
    (r : values n dst = BlsFp12Mul.reference (element m a) (element m b)) :
    Acc n dst (f * g) := by
  unfold BlsFp12Mul.reference at r
  rw [h.decode,g'.decode] at r
  exact r

theorem exponentiated (h : Acc m a f)
    (r : values n b = BlsFinalExponentiation.reference (element m a)) :
    Acc n b (finalExponentiation f) := by
  unfold BlsFinalExponentiation.reference at r
  rw [h.decode] at r
  exact r

theorem injective : Function.Injective fromFp12 := by
  rintro ⟨u,v⟩ ⟨w,z⟩ h
  unfold fromFp12 at h
  simp only [Prod.mk.injEq] at h
  have l := fromFp6_injective h.1
  have r := fromFp6_injective h.2
  subst w z
  rfl

theorem equal_one (h : Acc m a f) : values m a = oneValue ↔ f = 1 := by
  unfold BlsMillerLoop.Acc at h
  rw [h,← montgomery_one]
  exact injective.eq_iff

theorem finished {answer : Bool} (bal : Balance answer f [] []) (h : Acc m a f)
    (r : values n b = BlsFinalExponentiation.reference (element m a)) :
    values n b = oneValue ↔ answer = true :=
  (equal_one (exponentiated h r)).trans bal.test_one.symm

/-- The conjugate occupies the released entry array. Multiplication writes
to the old Miller output and the final 72-word copy restores the accumulator. -/
theorem group {t u : Arm64.Memory} {acc tmp entries : Word}
    (miller : Acc m tmp (BlsMillerLoop.reference xs))
    (conj : values n entries = BlsFp12Conjugate.ethlibReference (element m tmp))
    (held : Acc n acc f)
    (mul : values t tmp = BlsFp12Mul.reference (element n acc) (element n entries))
    (copy : BlsMiller.Copied t u tmp acc 72) :
    Acc u acc (flush f xs) :=
by
  have r := multiplied held (conjugated miller conj) mul
  unfold BlsMillerLoop.Acc at r ⊢
  rw [BlsMillerLoop.transfer_value copy,r]
  rfl

#print axioms conjugated
#print axioms multiplied
#print axioms exponentiated
#print axioms injective
#print axioms equal_one
#print axioms finished
#print axioms group

end Crypto.BlsPairingCheck
