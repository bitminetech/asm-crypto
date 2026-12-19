import Proofs.KzgVerifyImpl.Zone
import Proofs.BlsSkToPk.Staged

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)

theorem Twist.move {m n : Arm64.Memory} {xy one : Word} (h : Twist m xy one)
    (v : (⟨xy,192⟩ : Region).Valid) (w : (⟨one,48⟩ : Region).Valid)
    (a : Unchanged m n ⟨xy,192⟩) (b : Unchanged m n ⟨one,48⟩) :
    Twist n xy one := by
  have lane (i : Nat) (hi : i + 96 ≤ 192) :
      readFp2 n (xy + BitVec.ofNat 64 i) = readFp2 m (xy + BitVec.ofNat 64 i) :=
    fp2_bytes_agree n m (slice_valid ⟨xy,192⟩ i 96 v hi (by decide))
      (a.sub (slice_inside ⟨xy,192⟩ i 96 v hi (by decide)))
  have lo := lane 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at lo
  refine ⟨by rw [lo];exact h.x,by rw [lane 96 (by decide)];exact h.y,?_⟩
  exact (congrArg Crypto.BlsFpNeg.Words.value (words_agree n m w b)).trans h.one

#print axioms Twist.move

end Crypto.Kzg.VerifyImpl
