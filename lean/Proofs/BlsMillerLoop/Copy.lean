import Proofs.BlsMillerLoop.Accumulator
import Proofs.BlsMiller.Copy
import Proofs.BlsFp12CyclotomicPow.MontgomeryOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Copied)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicPow (oneValue montgomery_one)

variable {src dst : Word} {m n : Arm64.Memory} {f : Fp12}

theorem transfer_six (h : Copied m n src dst 72) (i : Nat) (hi : i < 2) :
    readFp6 n (dst + BitVec.ofNat 64 (288*i)) = readFp6 m (src + BitVec.ofNat 64 (288*i)) := by
  have part (k : Fin 3) :
      readFp2 n (dst + BitVec.ofNat 64 (288*i) + BlsFp6Neg.coefficientOffset k) =
      readFp2 m (src + BitVec.ofNat 64 (288*i) + BlsFp6Neg.coefficientOffset k) := by
    have hk := k.isLt
    have c := h.coordinate (3*i + k.val) (by omega)
    rw [show 96 * (3*i + k.val) = 288*i + 96*k.val by omega,BitVec.ofNat_add,
      ← BitVec.add_assoc,← BitVec.add_assoc] at c
    exact c
  unfold readFp6 BlsFp6Neg.coefficientRegion
  exact congrArg BlsFp6Neg.gatherFp6 (funext part)

theorem transfer_value (h : Copied m n src dst 72) : values n dst = values m src := by
  have low := transfer_six h 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at low
  have high : readFp6 n (dst+288#64) = readFp6 m (src+288#64) := transfer_six h 1 (by decide)
  unfold values
  rw [low,high]

theorem Acc.transfer (a : Acc m src f) (h : Copied m n src dst 72) : Acc n dst f :=
  (transfer_value h).trans a

theorem Acc.one (h : values m src = oneValue) : Acc m src Fp12.one := by
  rw [Acc,Fp12.one_eq_one,montgomery_one]
  exact h

theorem Acc.squared {t : Arm64.Memory} {work : Word} (a : Acc m src f)
    (h : values t work = BlsFp12Square.reference (BlsFp12Mul.element m src))
    (copy : Copied t n work dst 72) : Acc n dst f.square :=
  (transfer_value copy).trans (h.trans a.square)

theorem Acc.multiplied {t : Arm64.Memory} {work b : Word} {s : Step} (a : Acc m src f)
    (l : HasLine m b s)
    (h : values t work = BlsFp12MulLineStandard.reference (operands m src b))
    (copy : Copied t n work dst 72) : Acc n dst (f * s.line) :=
  (transfer_value copy).trans (h.trans (a.mul_line l))

#print axioms transfer_six
#print axioms transfer_value
#print axioms Acc.transfer
#print axioms Acc.one
#print axioms Acc.squared
#print axioms Acc.multiplied

end Crypto.BlsMillerLoop
