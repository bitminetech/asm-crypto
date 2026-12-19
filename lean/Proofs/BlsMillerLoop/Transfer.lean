import Proofs.BlsMillerLoop.Impact
import Proofs.BlsFp12Conjugate.CopyMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside source_word)

def Buffers.src (b : Buffers) (sq : Bool) := if sq then b.work else b.temp

def moved (b : Buffers) (sq : Bool) (m : Arm64.Memory) :=
  copyWords m b.f (b.src sq)

variable {b : Buffers} {m n : Arm64.Memory} {sq : Bool}

theorem Buffers.Valid.src (v : b.Valid) (sq : Bool) :
    (copiedRegion (b.src sq) 72).Valid ∧ Within (copiedRegion (b.src sq) 72) b.scratch := by
  cases sq
  · exact v.mul
  · exact v.square

theorem Buffers.Valid.apart (v : b.Valid) (sq : Bool) :
    (copiedRegion b.f 72).Disjoint (copiedRegion (b.src sq) 72) :=
  fun p h => v.outputScratch p ⟨h.1,(v.src sq).2 p h.2⟩

theorem moved_step (v : b.Valid) (m : Arm64.Memory) (sq : Bool) (i : Nat) (hi : i < 72) :
    (moved b sq m i).write64 (b.f + BitVec.ofNat 64 (8*i))
      ((moved b sq m i).read64 (b.src sq + BitVec.ofNat 64 (8*i))) = moved b sq m (i+1) := by
  unfold moved
  rw [source_word _ _ _ _ _ 72 v.output (v.src sq).1 (.inr (v.apart sq)) (Nat.le_refl _) hi]
  rfl

theorem moved_complete (v : b.Valid) (h : n = moved b sq m 72) :
    CopyBack b (b.src sq) m n := by
  subst n
  exact ⟨fun i => copied_word _ _ _ 72 i.val i.isLt (by decide),
    copied_outside _ _ _ 72 v.output⟩

theorem moved_zero (b : Buffers) (sq : Bool) (m : Arm64.Memory) : moved b sq m 0 = m := rfl

#print axioms Buffers.Valid.src
#print axioms Buffers.Valid.apart
#print axioms moved_step
#print axioms moved_complete
#print axioms moved_zero

end Crypto.BlsMillerLoop
