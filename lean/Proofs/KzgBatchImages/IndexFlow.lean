import Proofs.KzgBatchImages.CellRoutine
import Proofs.KzgBatchImages.IndexInput

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages.IndexCheck.Request

def ifVerify {α : Type} (q : Request) (v r : α) : α :=
  match q with | .cell _ => v | .recover _ => r

def routine : Request → CellRoutine
  | .cell _ => .verify
  | .recover _ => .recover

def wrapper : Request → Wrapper
  | .cell _ => .cell
  | .recover _ => .recover

/-- The checker can see the list, but not the setup or cell values. -/
def Same (q r : Request) : Prop := q.routine = r.routine ∧ q.indices = r.indices

theorem Result.same {q r : Request} {x y : BitVec 64} (a : q.Result x) (b : r.Result y)
    (pub : q.Same r) : x = y := by
  have ok {v : Request} (cont : v.Continue) : Crypto.Reference.KzgCellIndices.check v.indices = .ok := by
    cases v with
    | cell _ => exact cont.valid
    | recover _ => exact cont.2.2.2.2
  rcases a with ⟨rfl,go⟩ | ⟨rfl,_,bad⟩ <;> rcases b with ⟨rfl,go'⟩ | ⟨rfl,_,bad'⟩
  · rfl
  · rw [← pub.2,ok go] at bad'
    contradiction
  · rw [pub.2,ok go'] at bad
    contradiction
  · rfl

#print axioms Result.same
end Crypto.Kzg.BatchImages.IndexCheck.Request
