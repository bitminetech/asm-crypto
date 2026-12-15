import Reference.BlsKeyValidatePoint

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Neg (Point)

/-- The 152-byte entry. The point is meaningful only when the status is one. -/
structure Entry where
  status : BitVec 64
  key : FieldElement
  x : FieldElement
  y : FieldElement

def Entry.hit (old : Entry) (key : FieldElement) : Prop :=
  old.status ≠ 0#64 ∧ old.key = key

instance (old : Entry) (key : FieldElement) : Decidable (old.hit key) := by
  unfold Entry.hit
  infer_instance

/-- The point validator uses EthLib G1.keyValidatePoint and encodes the
    resulting coordinates in the native Montgomery representation. -/
def checked (key : FieldElement) (old : Entry) : Entry :=
  match BlsKeyValidatePoint.reference key with
  | none => ⟨2,key,old.x,old.y⟩
  | some p => ⟨1,key,p.x,p.y⟩

def fill (key : FieldElement) (old : Entry) : Entry :=
  if old.hit key then old else checked key old

/-- Addition is on natural numbers. A machine-word overflow must clamp to
    the cache length just as an ordinary overrun does. -/
def limit (first count capacity : Nat) : Nat := min (first + count) capacity

def reference (keys : Nat → FieldElement) (first count capacity : Nat)
    (cache : Nat → Entry) (i : Nat) : Entry :=
  if first ≤ i ∧ i < limit first count capacity then fill (keys i) (cache i) else cache i

/-- Only the initial empty tag is required before the first fill. -/
def Entry.Valid (e : Entry) : Prop := e.status = 0#64 ∨ e = checked e.key e

end Crypto.BlsKeyCacheFill
