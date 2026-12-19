import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgVerifyImpl.Push

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Stack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Bls (Fr)

def sourceSlot (late : Bool) : Slot := if late then .z else .y
def Layout.scalarInput (l : Layout) (late : Bool) := l.ptr (sourceSlot late)
def scalarInputVal (a : Input) (late : Bool) := if late then a.z else a.y

variable {l : Layout} {k : Stack} {late : Bool} {m : Arm64.Memory} {arg : Input}

theorem Operands.scalarInput (o : Operands l m arg) (late : Bool) :
    ScalarAt m (l.scalarInput late) (scalarInputVal arg late) := by
  cases late
  · exact o.y
  · exact o.z

theorem Layout.Valid.headSlot (v : l.Valid) (b : Slot) (w : Nat) (len : w ≤ b.width) :
    (⟨l.ptr b,w⟩ : Region).Valid ∧ Within ⟨l.ptr b,w⟩ (l.slot b) := by
  have e : regionSlice ⟨l.ptr b,b.width⟩ 0 w = ⟨l.ptr b,w⟩ := by simp [regionSlice]
  rw [l.at_slot,← e]
  exact ⟨regionSlice_valid _ _ _ (v.extent b) (by simpa using len),
    regionSlice_inside _ _ _ (v.extent b) (by simpa using len)⟩

theorem Layout.Valid.scalarInput (v : l.Valid) (late : Bool) :
    (⟨l.scalarInput late,32⟩ : Region).Valid ∧ Within ⟨l.scalarInput late,32⟩ (l.slot (sourceSlot late)) :=
  v.headSlot (sourceSlot late) 32 (by cases late <;> decide)

theorem Layout.Valid.negSpace (v : l.Valid) :
    (⟨l.work,32⟩ : Region).Valid ∧ Within ⟨l.work,32⟩ (l.slot .work) :=
  v.headSlot .work 32 (by decide)

theorem Layout.Valid.negSeparate (v : l.Valid) (late : Bool) :
    (⟨l.work,32⟩ : Region).Disjoint ⟨l.scalarInput late,32⟩ :=
  fun p h => v.distinct (show Slot.work ≠ sourceSlot late by cases late <;> decide) p
    ⟨v.negSpace.2 p h.1,(v.scalarInput late).2 p h.2⟩

#print axioms Operands.scalarInput
#print axioms Layout.Valid.headSlot
#print axioms Layout.Valid.scalarInput
#print axioms Layout.Valid.negSpace
#print axioms Layout.Valid.negSeparate

end Crypto.Kzg.VerifyImpl
