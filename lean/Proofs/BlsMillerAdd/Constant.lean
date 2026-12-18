import Proofs.BlsMillerAdd.One
import Proofs.BlsMiller.Grants
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 17000
set_option exponentiation.threshold 512
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller (Layout Space Fixed owned)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside prefix_subset copyWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305 (Word)

structure Constant (l : Layout) (own : Nat) (m : Arm64.Memory) (src : Word) : Prop where
  valid : (copiedRegion src 6).Valid
  fixed : Fixed l own (copiedRegion src 6)
  value : (readWords m src).value = 2^384 % BlsFpNeg.modulus

variable {l : Layout} {own : Nat} {m n : Arm64.Memory} {src : Word}

theorem Constant.preserve (h : Constant l own m src)
    (same : ∀ p, ¬owned l own p → n.cells p = m.cells p) :
    Constant l own n src := by
  refine ⟨h.valid,h.fixed,?_⟩
  rw [← h.value]
  exact congrArg BlsFpNeg.Words.value (BlsFp2Mul.read_field_agree src h.valid
    (fun p hit => same p (fun w => h.fixed p w hit)))

theorem Constant.pool (h : Constant l own m src) (a : Space l own) :
    Pool m (l.work + 192#64) src := by
  refine ⟨(z_region a.valid).1,h.valid,?_,h.value⟩
  intro p hit
  have inside := staged_inside a.valid true p ((z_region a.valid).2.2 p hit.1)
  exact h.fixed p (a.owned_bank (b := .work) (by decide) p inside) hit.2

theorem Constant.after_q (h : Constant l own m src) (a : Space l own) (add : l.addition = true)
    (written : n = copyWords m l.work l.q 24) : Pool n (l.work + 192#64) src := by
  apply Constant.pool _ a
  apply h.preserve
  intro p no
  rw [written]
  apply copied_outside _ _ _ _ (q_regions a.valid add).2.1
  intro hit
  have inside := staged_inside a.valid true p
    (prefix_subset (base := l.work) (n := 24) (count := 36) (by decide) hit)
  exact no (a.owned_bank (b := .work) (by decide) p inside)

#print axioms Constant.preserve
#print axioms Constant.pool
#print axioms Constant.after_q

end Crypto.BlsMillerAdd
