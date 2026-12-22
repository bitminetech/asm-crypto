import Proofs.Secp256k1Sign.Scalars
import Proofs.Secp256k1Sign.BufferUpdate

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 550000
set_option maxRecDepth 22000

def Cell.address (c : Cell) (sp : BitVec 64) := sp + BitVec.ofNat 64 c.offset

theorem Cell.layout (c : Cell) :
    424 ≤ c.offset ∧ c.offset + 32 ≤ 1000 ∧ c.offset % 8 = 0 ∧ c.region.size = 32 := by
  cases c <;> decide +kernel

theorem Cell.apart {a b : Cell} (different : a ≠ b) :
    a.offset + 32 ≤ b.offset ∨ b.offset + 32 ≤ a.offset := by
  have eq := cell_separation a b different
  simp only [Frame.Region.separate,Frame.Region.endPos,decide_eq_true_eq,
    a.layout.2.2.2,b.layout.2.2.2] at eq
  exact eq

/-- Temporary cells need only be canonical after their first assignment. -/
def Cell.first : Cell → Nat
  | .s => 5
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | _ => 0

theorem scalar_inputs : ∀ j : Fin 9,
    (scalarAt j).left.first ≤ j.val ∧ (scalarAt j).left ≠ (scalarAt j).dst ∧
    ((scalarAt j).right.toList.all (fun b => decide (b.first ≤ j.val ∧ b ≠ (scalarAt j).dst ∧ b ≠ (scalarAt j).left)) = true) ∧
    808 ≤ (scalarAt j).dst.offset ∧ (scalarAt j).dst.offset + 32 ≤ 936 := by decide +kernel

theorem scalar_initialized (j : Fin 9) (c : Cell) (used : c.first ≤ j.val + 1)
    (other : c ≠ (scalarAt j).dst) : c.first ≤ j.val := by
  revert used other
  have all : ∀ k : Fin 9, c.first ≤ k.val + 1 → c ≠ (scalarAt k).dst → c.first ≤ k.val := by
    cases c <;> decide +kernel
  exact all j

def valuesAt (m : Memory) (sp : BitVec 64) (c : Cell) := (readLimbs m (c.address sp)).value

structure ScalarState (m : Memory) (sp : BitVec 64) (step : Nat) (v : Cell → Nat) : Prop where
  read : ∀ c, valuesAt m sp c = v c
  canonical : ∀ c, c.first ≤ step → v c < order

variable {m n : Memory} {sp : BitVec 64} {depth d e k r : Nat} {v : Cell → Nat}

attribute [local irreducible] initialCells Crypto.P256.ModMul.referenceValue Crypto.P256.ModPow.referenceValue

private theorem seed_state {square : Nat} (old : Cell → Nat)
    (secret : old .d = d) (digest : old .e = e) (one : old .one = 1)
    (sq : old .r2 = square) (hsq : square < order)
    (nonce : old .k = k) (residue : old .r = r)
    (hd : d < order) (he : e < order) (hk : k < order) (hr : r < order) :
    (∀ c, old c = contents r d e k square old c) ∧
    (∀ c : Cell, c.first ≤ 0 → contents r d e k square old c < order) := by
  constructor
  · intro c
    cases c
    · exact secret
    · exact digest
    · exact nonce
    · exact residue
    · rfl
    · rfl
    · rfl
    · rfl
    · exact one
    · exact sq
  · intro c h
    cases c
    · exact hd
    · exact he
    · exact hk
    · exact hr
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · simp [Cell.first] at h
    · exact (by decide +kernel : 1 < order)
    · exact hsq

theorem ScalarState.initial (frame : SigningFrame m sp d e)
    (nonce : valuesAt m sp .k = k) (residue : valuesAt m sp .r = r)
    (hd : d < order) (he : e < order) (hk : k < order) (hr : r < order) :
    ScalarState m sp 0 (initialCells r d e k (valuesAt m sp)) := by
  have hsq : R2 < order := by
    unfold R2
    exact Nat.mod_lt _ (by decide +kernel)
  have h := seed_state (valuesAt m sp) (d := d) (e := e) (square := R2)
    frame.secret frame.digest frame.constants.one frame.constants.square hsq nonce residue hd he hk hr
  unfold initialCells
  exact ⟨h.1,h.2⟩

theorem scalar_written (j : Fin 9) (v : Cell → Nat) :
    scalarStep v j (scalarAt j).dst < order := by
  unfold scalarStep updateCells
  dsimp only
  rw [if_pos rfl]
  split
  · unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact Nat.mod_lt _ (by decide +kernel)
  · split
    · exact Nat.mod_lt _ (by decide +kernel)
    · exact product_lt _ _

theorem ScalarState.advance (j : Fin 9) (start : ScalarState m sp j.val v)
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

end Crypto.Secp256k1.Sign
