import Proofs.Secp256k1Sign.ScalarState
import Proofs.Secp256k1Sign.Stable
import Proofs.P256PointLoad.ARMField

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.Baseline (Region)

set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

def fieldKind (j : Fin 9) : FieldOp :=
  if operation (scalarSite j) = .sum then .add else .mul

theorem field_kind (j : Fin 9) : fieldKind j = .add ∨ fieldKind j = .mul := by
  unfold fieldKind
  split <;> simp

def inverseN : Nat := 0x4b0dff665588b13f

theorem order_modulus : Modulus order inverseN := by
  constructor <;> decide +kernel

def orderRecord (pool : BitVec 64) : Region := ⟨pool,104⟩

structure OrderAt (m : Memory) (pool : BitVec 64) : Prop where
  modulus : (readLimbs m pool).value = order
  inverse : (m.read64 (pool + 32#64)).toNat = inverseN

variable {m n : Memory} {sp pool : BitVec 64} {depth : Nat} {v : Cell → Nat}
  {j : Fin 9} {b : Cell}

theorem OrderAt.transport (h : OrderAt m pool) (same : Stable m n sp depth)
    (fit : (orderRecord pool).Valid) (away : (work sp depth).Disjoint (orderRecord pool)) :
    OrderAt n pool := by
  have clear : ClearRange sp depth pool 104 := ClearRange.region fit away
  exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (same.first clear (by decide))).trans h.modulus,
    (congrArg BitVec.toNat (same.word clear 32 (by decide))).trans h.inverse⟩

theorem scalar_right (right : (scalarAt j).right = some b) :
    b.first ≤ j.val ∧ b ≠ (scalarAt j).dst ∧ b ≠ (scalarAt j).left := by
  have facts := (scalar_inputs j).2.2.1
  simpa [right] using facts

theorem scalar_cell (w : Space sp depth) (c : Cell) :
    (slotAt sp c.offset 32).Valid ∧ Within (slotAt sp c.offset 32) (work sp depth) :=
  w.slot _ _ c.layout.2.1

theorem scalar_fit (w : Space sp depth) (link size : Nat) (fits : link + size ≤ depth) (c : Cell) :
    (substack sp link size).Disjoint (slotAt sp c.offset 32) :=
  w.stack_slot _ _ _ _ fits c.layout.2.1

theorem ScalarState.left (s : ScalarState m sp j.val v) :
    (readLimbs m ((scalarAt j).left.address sp)).value < order := by
  exact lt_of_eq_of_lt (s.read _) (s.canonical _ (scalar_inputs j).1)

theorem ScalarState.right (s : ScalarState m sp j.val v) (right : (scalarAt j).right = some b) :
    (readLimbs m (b.address sp)).value < order :=
  lt_of_eq_of_lt (s.read _) (s.canonical _ (scalar_right right).1)

theorem ScalarState.field (s : ScalarState m sp j.val v) (right : (scalarAt j).right = some b) :
    fieldValue (fieldKind j) order (valuesAt m sp (scalarAt j).left) (valuesAt m sp b) =
      scalarStep v j (scalarAt j).dst := by
  rw [s.read,s.read]
  unfold scalarStep updateCells fieldKind
  dsimp only
  rw [if_pos rfl,right]
  split <;> rfl

theorem ScalarState.power (s : ScalarState m sp j.val v) (right : (scalarAt j).right = none) :
    Crypto.P256.ModPow.referenceValue order (valuesAt m sp (scalarAt j).left) (order-2) =
      scalarStep v j (scalarAt j).dst := by
  rw [s.read]
  unfold scalarStep updateCells
  dsimp only
  rw [if_pos rfl,right]

theorem scalar_store {c : Cell} {k : Nat} (space : Space sp depth)
    (store : Stored m n (c.address sp) k) :
    BufferUpdate m n sp depth c.offset 32 ∧ valuesAt n sp c = k := by
  refine ⟨?_,store.value⟩
  apply BufferUpdate.child space c.layout.2.1 (link := 0) (bytes := 0) (by omega)
  intro p _ outside _
  exact store.outside p (Crypto.ARM64.Imported.caller_outside_delta _ (scalar_cell space c).1 p outside)

end Crypto.Secp256k1.Sign
