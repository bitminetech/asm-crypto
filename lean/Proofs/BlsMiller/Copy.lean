import Proofs.BlsMiller.Native
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMiller

open BlsFp6Neg (readFp2)
open BlsFpNeg.ARM64 (readWords)
open BlsG2Add (wordAt)
open Poly1305 (Word)

/-- Postcondition of a complete sequence of 64-bit transfers. The
    source is read from the memory at entry to the copy. -/
def Copied (m n : Arm64.Memory) (src dst : Word) (words : Nat) : Prop :=
  ∀ i : Fin words, wordAt n dst i.val = wordAt m src i.val

variable {m n : Arm64.Memory} {src dst : Word} {words : Nat}

theorem Copied.coordinate (h : Copied m n src dst words) (i : Nat) (fits : 12 * i + 12 ≤ words) :
    readFp2 n (dst + BitVec.ofNat 64 (96*i)) = readFp2 m (src + BitVec.ofNat 64 (96*i)) := by
  have component (k : Nat) (bound : 6 * k + 6 ≤ words) :
      readWords n (dst + BitVec.ofNat 64 (48*k)) = readWords m (src + BitVec.ofNat 64 (48*k)) := by
    have lane (j : Fin 6) :
        n.read64 ((dst + BitVec.ofNat 64 (48*k)) + BitVec.ofNat 64 (8*j.val)) =
        m.read64 ((src + BitVec.ofNat 64 (48*k)) + BitVec.ofNat 64 (8*j.val)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 48*k+8*j.val = 8*(6*k+j.val) by omega]
      exact h ⟨_, by have := j.isLt; omega⟩
    have first := lane 0
    simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at first
    simp only [readWords, BlsFpNeg.Words.mk.injEq]
    exact ⟨first, lane 1, lane 2, lane 3, lane 4, lane 5⟩
  have re := component (2*i) (by omega)
  have im := component (2*i+1) (by omega)
  rw [show 48 * (2*i) = 96*i by omega] at re
  rw [show 48 * (2*i+1) = 96*i + 48 by omega, BitVec.ofNat_add] at im
  unfold readFp2
  rw [BitVec.add_assoc, BitVec.add_assoc, re, im]

theorem Copied.first (h : Copied m n src dst words) (fits : 12 ≤ words) :
    readFp2 n dst = readFp2 m src := by
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h.coordinate 0 fits

theorem Copied.point (h : Copied m n src dst 36) :
    BlsG2Double.readPoint n dst = BlsG2Double.readPoint m src := by
  have y : readFp2 n (dst + 96#64) = readFp2 m (src + 96#64) := h.coordinate 1 (by decide)
  have z : readFp2 n (dst + 192#64) = readFp2 m (src + 192#64) := h.coordinate 2 (by decide)
  unfold BlsG2Double.readPoint
  rw [h.first (by decide), y, z]

theorem Copied.affine (h : Copied m n src dst 24) : readQ n dst = readQ m src := by
  have y : readFp2 n (dst + 96#64) = readFp2 m (src + 96#64) := h.coordinate 1 (by decide)
  unfold readQ
  rw [h.first (by decide), y]

#print axioms Copied.coordinate
#print axioms Copied.first
#print axioms Copied.point
#print axioms Copied.affine

end Crypto.BlsMiller
