import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalShape

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private theorem affineDistance (base a b : Addr) :
    base + a - (base + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a = a + base := by ac_rfl
    _ = ((a - b) + b) + base := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

structure SeedFinalStack (final : CPU) : Prop where
  inputDisjoint : ∀ i < 128, outsideFrame (seedFinalizeEntered final) (seedBuffer (seedFinalizeEntered final) + BitVec.ofNat 64 i)
  hashDisjoint : ∀ i < 64, outsideFrame (seedFinalizeEntered final) ((seedFinalizeEntered final).reg 10#5 + BitVec.ofNat 64 i)
  outputDisjoint : ∀ i : Fin 8, ∀ j : Fin 8,
    64 ≤ ((seedFinalizeEntered final).reg 10#5 + wordOffset i.val + BitVec.ofNat 64 j.val -
      (seedFinalizeEntered final).reg 11#5).toNat
  recover : SeedFinalizeSaved final

set_option maxRecDepth 8192 in
theorem seedWrapper_finalStack (s : CPU) (shape : SeedFinalEntryGeometry s)
    (destination : s.reg 11#5 = seedWrapperContext s + 496#64) (even : s.pc.toNat % 2 = 0) :
    SeedFinalStack (seedWrapperFinalEntry s) := by
  let final := seedWrapperFinalEntry s
  let opened := seedFinalizeEntered final
  have relative (p : Addr) : seedWrapperContext s + p - (seedWrapperContext s - 864#64) = p + 864#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_assoc, BitVec.add_comm 864#64, BitVec.sub_add_cancel, BitVec.add_comm]
  have buffer : seedBuffer opened = seedWrapperContext s + 72#64 := by
    rw [seedBuffer, show opened.reg 10#5 = _ from shape.ctx]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i hi
    rw [outsideFrame, show localBase opened = _ from shape.localStack, buffer, BitVec.add_assoc, relative]
    rw [← show BitVec.ofNat 64 72 = 72#64 from rfl, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 72 + i + 864 < 2^64 by omega)]
    omega
  · intro i hi
    rw [outsideFrame, shape.localStack, shape.ctx, relative, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + 864 < 2^64 by omega)]
    omega
  · intro i j
    rw [shape.ctx, shape.dest, destination, BitVec.add_assoc, affineDistance]
    exact (show ∀ (i : Fin 8) (j : Fin 8),
      64 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 496#64).toNat by decide +kernel) i j
  · rw [shape.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even]
    decide
  · intro i j
    dsimp only
    rw [shape.saved, shape.ctx, buffer, shape.dest, destination]
    let ctx := seedWrapperContext s
    have address : ctx - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
        ctx + (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [show seedWrapperContext s - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val = _ from address]
    have zero : ctx = ctx + 0#64 := (BitVec.add_zero ctx).symm
    change 128 ≤ (ctx + _ - (ctx + 72#64)).toNat ∧
      64 ≤ (ctx + _ - ctx).toNat ∧ 64 ≤ (ctx + _ - (ctx + 496#64)).toNat
    rw [affineDistance, affineDistance]
    have middle : ctx + (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)) - ctx =
        (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)) - 0#64 := by
      exact (congrArg (fun q : Addr => ctx + _ - q) zero).trans (affineDistance _ _ _)
    rw [middle]
    exact (show ∀ (i : Fin 13) (j : Fin 8),
      128 ≤ (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 72#64).toNat ∧
      64 ≤ (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 0#64).toNat ∧
      64 ≤ (-112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 496#64).toNat by decide +kernel) i j

end Crypto.Ed25519.PublicKey.RISCV64
