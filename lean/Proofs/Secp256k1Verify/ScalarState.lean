import Proofs.Secp256k1Verify.Scalars
import Proofs.Secp256k1Verify.BufferUpdate

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Arm64 (Memory)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

def Cell.address (c : Cell) (sp : BitVec 64) := sp + BitVec.ofNat 64 c.offset

theorem Cell.layout (c : Cell) :
    544 ≤ c.offset ∧ c.offset + 32 ≤ 832 ∧ c.offset % 8 = 0 := by
  cases c <;> decide +kernel

theorem Cell.apart {a b : Cell} (different : a ≠ b) :
    a.offset + 32 ≤ b.offset ∨ b.offset + 32 ≤ a.offset := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

/-- Temporary cells need only be canonical after their first assignment. -/
def Cell.first : Cell → Nat
  | .t => 1
  | .w => 2
  | .u1 => 5
  | .u2 => 8
  | _ => 0

theorem scalar_inputs : ∀ j : Fin 8,
    (scalarAt j).left.first ≤ j.val ∧ (scalarAt j).left ≠ (scalarAt j).dst ∧
    ((scalarAt j).right.toList.all (fun b => decide (b.first ≤ j.val ∧ b ≠ (scalarAt j).dst ∧ b ≠ (scalarAt j).left)) = true) ∧
    576 ≤ (scalarAt j).dst.offset ∧ (scalarAt j).dst.offset + 32 ≤ 768 := by decide +kernel

theorem scalar_initialized (j : Fin 8) (c : Cell) (used : c.first ≤ j.val + 1)
    (other : c ≠ (scalarAt j).dst) : c.first ≤ j.val := by
  revert used other
  have all : ∀ k : Fin 8, c.first ≤ k.val + 1 → c ≠ (scalarAt k).dst → c.first ≤ k.val := by
    cases c <;> decide +kernel
  exact all j

def valuesAt (m : Memory) (sp : BitVec 64) (c : Cell) := (readLimbs m (c.address sp)).value

structure ScalarState (m : Memory) (sp : BitVec 64) (step : Nat) (v : Cell → Nat) : Prop where
  read : ∀ c, valuesAt m sp c = v c
  canonical : ∀ c, c.first ≤ step → v c < order

variable {m n : Memory} {sp : BitVec 64} {depth r s e : Nat} {v : Cell → Nat}

attribute [local irreducible] initialCells Crypto.P256.ModMul.referenceValue Crypto.P256.ModPow.referenceValue

private theorem seed_state {sq : Nat} (old : Cell → Nat)
    (hr : old .r = r) (hs : old .s = s) (he : old .e = e)
    (one : old .one = 1) (square : old .r2 = sq)
    (br : r < order) (bs : s < order) (be : e < order) (bound : sq < order) :
    (∀ c, old c = contents r s e sq old c) ∧
    (∀ c : Cell, c.first ≤ 0 → contents r s e sq old c < order) := by
  constructor
  · intro c
    cases c
    · exact hr
    · exact hs
    · exact he
    · rfl
    · rfl
    · rfl
    · rfl
    · exact one
    · exact square
  · intro c h
    cases c
    · exact br
    · exact bs
    · exact be
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · exact (by decide +kernel : 1 < order)
    · exact bound

theorem ScalarState.initial
    (hr : valuesAt m sp .r = r) (hs : valuesAt m sp .s = s)
    (he : valuesAt m sp .e = e) (one : valuesAt m sp .one = 1)
    (square : valuesAt m sp .r2 = R2)
    (br : r < order) (bs : s < order) (be : e < order) :
    ScalarState m sp 0 (initialCells r s e (valuesAt m sp)) := by
  have lt : R2 < order := by
    unfold R2
    exact Nat.mod_lt _ (by decide +kernel)
  have h := seed_state (valuesAt m sp) hr hs he one square br bs be lt
  unfold initialCells
  exact ⟨h.1,h.2⟩

theorem scalar_written (j : Fin 8) (v : Cell → Nat) :
    scalarStep v j (scalarAt j).dst < order := by
  unfold scalarStep updateCells
  dsimp only
  rw [if_pos rfl]
  split
  · unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact Nat.mod_lt _ (by decide +kernel)
  · exact product_lt _ _

theorem ScalarState.advance (j : Fin 8) (start : ScalarState m sp j.val v)
    (update : BufferUpdate m n sp depth (scalarAt j).dst.offset 32)
    (output : valuesAt n sp (scalarAt j).dst = scalarStep v j (scalarAt j).dst) :
    ScalarState n sp (j.val+1) (scalarStep v j) := by
  constructor
  · intro c
    by_cases eq : c = (scalarAt j).dst
    · exact eq.symm ▸ output
    · have same : scalarStep v j c = v c := if_neg eq
      rw [same,← start.read c]
      exact congrArg Crypto.P256.ModAdd.Words.value (update.word c.offset c.layout.2.1 (Cell.apart eq))
  · intro c used
    by_cases eq : c = (scalarAt j).dst
    · rw [eq]
      exact scalar_written _ _
    · have same : scalarStep v j c = v c := if_neg eq
      rw [same]
      exact start.canonical c (scalar_initialized j c used eq)

end Crypto.Secp256k1.Verify
