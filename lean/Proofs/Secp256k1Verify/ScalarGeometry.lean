import Proofs.Secp256k1Verify.ScalarField

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Arm64 (Memory)

set_option maxHeartbeats 2400000

structure ScalarGeometry (sp pool : BitVec 64) (depth : Nat) : Prop where
  space : Space sp depth
  valid : (orderRecord pool).Valid
  away : (work sp depth).Disjoint (orderRecord pool)
  aligned : pool.toNat % 8 = 0

variable {sp pool : BitVec 64} {depth : Nat}

theorem ScalarGeometry.short (g : ScalarGeometry sp pool depth) :
    (⟨pool,40⟩ : Region).Valid ∧ (work sp depth).Disjoint ⟨pool,40⟩ := by
  have bound := g.valid
  simp only [orderRecord,Region.Valid] at bound
  constructor
  · simp only [Region.Valid]
    omega
  · intro p pair
    apply g.away p
    refine ⟨pair.1,?_⟩
    have := pair.2
    simp only [orderRecord,Region.Contains] at this ⊢
    omega

theorem ScalarGeometry.order_separate (g : ScalarGeometry sp pool depth) (c : Cell) (i : Fin 32) :
    32 ≤ (pool + BitVec.ofNat 64 i.val - c.address sp).toNat := by
  have table := caller_region_contains_offset _ g.valid i.val (show i.val < 104 from by omega)
  have slot := scalar_cell g.space c
  exact caller_outside_delta _ slot.1 _ (fun hp => g.away _ ⟨slot.2 _ hp,table⟩)

theorem Space.link_separate (w : Space sp depth) (cap : 8 ≤ depth) (c : Cell) (i : Fin 8) :
    32 ≤ (sp - 8#64 + BitVec.ofNat 64 i.val - c.address sp).toNat := by
  have fit := (w.stack 0 8 cap).1
  have sep := scalar_fit w 0 8 cap c
  rw [Space.link_slot] at fit sep
  have inside := caller_region_contains_offset _ fit i.val i.isLt
  exact caller_outside_delta _ (scalar_cell w c).1 _ (fun hp => sep _ ⟨inside,hp⟩)

structure LeafData (m : Memory) (sp pool : BitVec 64) (depth : Nat) (j : Fin 8)
    (b : Cell) (v : Cell → Nat) : Prop where
  shape : ScalarGeometry sp pool depth
  literal : OrderAt m pool
  state : ScalarState m sp j.val v
  right : (scalarAt j).right = some b

theorem LeafData.lhs {j b v m} (h : LeafData m sp pool depth j b v) :
    valuesAt m sp (scalarAt j).left < order := h.state.left

theorem LeafData.rhs {j b v m} (h : LeafData m sp pool depth j b v) :
    valuesAt m sp b < order := h.state.right h.right

end Crypto.Secp256k1.Verify
