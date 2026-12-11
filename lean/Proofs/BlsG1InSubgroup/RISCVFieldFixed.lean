import Proofs.BlsG1InSubgroup.RISCVFieldCaller

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort (ScheduledCode)
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_cells_eq)
open Crypto.Baseline (Region)

private theorem protected_offsets {base : Addr} {original s t : CPU}
    (frame : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
      t.mem.cells p = s.mem.cells p) {r : Region}
    (valid : r.Valid) (apart : (fullStack original).Disjoint r)
    (held : ∀ p, r.Contains p → (scopeAt base original).protected p) :
    ∀ j < r.bytes, t.mem.cells (r.base + BitVec.ofNat 64 j) = s.mem.cells (r.base + BitVec.ofNat 64 j) := by
  intro j hj
  have inside := caller_region_contains_offset r valid j hj
  exact frame _ (held _ inside) (fun h => apart _ ⟨h,inside⟩)

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (codeRegion constantRegion poolAddress)

theorem FixedResources.after_cells {base : Addr} {original s t : CPU}
    {env : MemorySchedule (scopeAt base original).protected}
    (fixed : FixedResources base original s)
    (frame : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
      t.mem.cells p = s.mem.cells p)
    (code : ScheduledCode env Crypto.BlsFpMul.Standard.riscvInstructions (productAnchor base original).pc t) :
    FixedResources base original t := by
  have poolHeld (p : Addr) (hp : (constantRegion (productAnchor base original)).Contains p) :
      (scopeAt base original).protected p := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  have keeps := protected_offsets frame fixed.poolValid fixed.poolApart poolHeld
  refine ⟨fixed.codeAligned,code.image,fixed.codeValid,code.place.executable,fixed.codeApart,
    fixed.poolValid,fixed.poolAligned,fixed.poolApart,?_,?_,?_⟩
  · intro p hp
    rw [canRead_cells_eq t.mem s.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simp only [zero, BitVec.add_zero]
      exact frame p (poolHeld p hp) (fun h => fixed.poolApart p ⟨h,hp⟩))]
    exact fixed.poolRead p hp
  · have same := read_limbs_preserved (addr := poolAddress (productAnchor base original))
      (fun j hj => keeps j (by change j < 56; omega))
    exact same.trans fixed.constants
  · rw [← fixed.inverse]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    change t.mem.cells (poolAddress (productAnchor base original) + BitVec.ofNat 64 48 + BitVec.ofNat 64 j) =
      s.mem.cells (poolAddress (productAnchor base original) + BitVec.ofNat 64 48 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keeps _ (by change 48 + j.val < 56; have := j.isLt; omega)

#print axioms FixedResources.after_cells

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (modulusRegion entryConstantAddr)

theorem FixedResources.after_cells {base : Addr} {original s t : CPU}
    {env : MemorySchedule (scopeAt base original).protected}
    (fixed : FixedResources base original s)
    (frame : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
      t.mem.cells p = s.mem.cells p)
    (code : ScheduledCode env Crypto.BlsFpAdd.StandardImage.riscvInstructions (sumBase base) t) :
    FixedResources base original t := by
  have poolHeld (p : Addr) (hp : (modulusRegion (sumBase base)).Contains p) :
      (scopeAt base original).protected p := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))
  have keeps := protected_offsets frame fixed.pool.extent fixed.poolApart poolHeld
  refine ⟨fixed.codeAligned,code.image,fixed.codeValid,code.place.executable,
    fixed.codeApart,fixed.poolAligned,fixed.poolApart,⟨fixed.pool.extent,?_⟩,?_⟩
  · intro p hp
    rw [canRead_cells_eq t.mem s.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simp only [zero,BitVec.add_zero]
      exact frame p (poolHeld p hp) (fun h => fixed.poolApart p ⟨h,hp⟩))]
    exact fixed.pool.read p hp
  · exact (read_limbs_preserved (addr := entryConstantAddr (sumBase base)) keeps).trans fixed.constants

#print axioms FixedResources.after_cells

end Sum

end Crypto.BlsG1InSubgroup.RISCV64
