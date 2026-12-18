import Proofs.BlsMillerDouble.Output
import Proofs.BlsFp12Conjugate.CopyMemory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
namespace Crypto.BlsMillerDouble

open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside)

variable {l : Layout}

theorem copy_regions (v : l.Valid) (dbl : l.addition = false) :
    (copiedRegion (l.work + 672#64) 12).Valid ∧
    (copiedRegion (l.t + 192#64) 12).Valid ∧
    (copiedRegion (l.t + 192#64) 12).Disjoint (copiedRegion (l.work + 672#64) 12) := by
  have src : l.fits .w7 := by
    change 672 + 96 ≤ if l.addition then 672 else 768
    rw [dbl]
    decide
  have dst : l.fits .z := by change 192 + 96 ≤ 288; decide
  rw [show copiedRegion (l.work + 672#64) 12 = l.slot .w7 from rfl,
    show copiedRegion (l.t + 192#64) 12 = l.slot .z from rfl]
  exact ⟨Layout.slot_valid v src, Layout.slot_valid v dst, Layout.separate v dst src (by decide)⟩

theorem copy_finish {m n : Arm64.Memory} (v : l.Valid)
    (h : n = copyWords m (l.t + 192#64) (l.work + 672#64) 12) :
    Finish l false m n := by
  subst n
  refine ⟨by simp, fun _ i => copied_word m (l.t + 192#64) (l.work + 672#64) 12 i.val i.isLt (by decide), ?_⟩
  exact copied_outside m (l.t + 192#64) (l.work + 672#64) 12
    (by rw [show copiedRegion (l.t + 192#64) 12 = l.slot .z from rfl]
        exact Layout.slot_valid v (k := .z) (by change 192 + 96 ≤ 288; decide))

#print axioms copy_regions
#print axioms copy_finish

end Crypto.BlsMillerDouble
