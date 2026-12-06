import Proofs.Ed25519PublicKey.RISCV64ExpandSetup
import Proofs.SHA512Block.RISCV64SeedWrapperData

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase)
open Crypto.SHA512Block.RISCV64 (WrapperSeedGeometry seedWrapperContext)

private theorem apart (p off gap : Addr) : p + off - (p - gap) = off + gap := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + off = off + p := BitVec.add_comm _ _
    _ = off + (gap + (p - gap)) := by rw [BitVec.add_comm gap, BitVec.sub_add_cancel]
    _ = (off + gap) + (p - gap) := (BitVec.add_assoc _ _ _).symm

private theorem ctxBelow (p : Addr) : p - 320#64 - 112#64 = p - 432#64 := by
  rw [BitVec.sub_sub]
  rfl

private theorem countBelow (p : Addr) : p - 320#64 + 64#64 = p - 256#64 := by
  rw [show 320#64 = 256#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem bufferBelow (p : Addr) : p - 320#64 + 72#64 = p - 248#64 := by
  rw [show 320#64 = 248#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem expandHash_geometry (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) :
    WrapperSeedGeometry (expandHashEntry s) seed := by
  let entry := expandHashEntry s
  have view : ExpandHashEntryView s entry seed := expandHashEntry_effect s seed inv
  have ctx : seedWrapperContext entry = s.reg 2#5 - 320#64 := by
    unfold seedWrapperContext reservedStack
    rw [view.stack]
  have save : savedBase entry = s.reg 2#5 - 112#64 := by rw [savedBase, view.stack]
  refine ⟨view.len, view.seedBytes, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [view.descriptor, save, ctx, ctxBelow, BitVec.add_assoc]
    simp only [apart]
    have numeric : ∀ j : Fin 16,
        104 ≤ (8#64 + BitVec.ofNat 64 j.val + 112#64).toNat ∧
          72 ≤ (8#64 + BitVec.ofNat 64 j.val + 320#64).toNat ∧
          104 ≤ (8#64 + BitVec.ofNat 64 j.val + 432#64).toNat := by decide +kernel
    exact numeric ⟨i, hi⟩
  · intro i hi
    dsimp only
    rw [view.source, save, ctx, ctxBelow, countBelow, bufferBelow, BitVec.add_assoc]
    simp only [apart]
    have numeric : ∀ j : Fin 32,
        104 ≤ (24#64 + BitVec.ofNat 64 j.val + 112#64).toNat ∧
          72 ≤ (24#64 + BitVec.ofNat 64 j.val + 320#64).toNat ∧
          104 ≤ (24#64 + BitVec.ofNat 64 j.val + 432#64).toNat ∧
          8 ≤ (24#64 + BitVec.ofNat 64 j.val + 256#64).toNat ∧
          32 ≤ (24#64 + BitVec.ofNat 64 j.val + 248#64).toNat := by decide +kernel
    exact numeric ⟨i, hi⟩

end Crypto.Ed25519.PublicKey.RISCV64
