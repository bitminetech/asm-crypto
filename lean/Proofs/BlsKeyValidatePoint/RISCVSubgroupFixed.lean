import Proofs.BlsKeyValidatePoint.RISCVSubgroupScope

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.Baseline (Region)
open Crypto.RISCV64.SailPort (ChunkCodePlacement ScheduledCode)
open Crypto.BlsG1InSubgroup.RISCV64 (ScalarFixedResources scalarSeed scalarFixed scalarAnchor
  scalar_fixed_pc scalarLiteral fixed_loaded fixed_infinity fixed_children RegionCells)
open Crypto.BlsG1Mul.Standard.RISCV64 (Image imagesAt images_public entryLiteral addBase)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq caller_region_contains_offset)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.BlsG1Mul.Standard.RISCV64.imagesAt addBase

theorem code_across_cells {P : Addr → Prop} {env : MemorySchedule P} {chunks : List (Array UInt8)}
    {whereAt : Addr} {s t : CPU}
    (code : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) whereAt chunks)
    (place : ChunkCodePlacement chunks whereAt s.mem)
    (held : ∀ j < byteLength chunks + 2, P (whereAt + BitVec.ofNat 64 j))
    (cells : ∀ j < byteLength chunks + 2,
      t.mem.cells (whereAt + BitVec.ofNat 64 j) = s.mem.cells (whereAt + BitVec.ofNat 64 j)) :
    ScheduledCode env chunks whereAt t := by
  exact ⟨fun j hj => (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)))).trans (code j hj),
    ⟨place.window, (canExec_cells_eq _ _ _ _ cells).trans place.executable, place.packed⟩,
    fun j hj => held j (by omega), fun tick cpu ok =>
      (canExec_cells_eq _ _ _ _ (fun j hj => (env.preserves tick cpu _ (held j hj)).symm)).trans ok⟩

theorem subgroup_scalar_fixed {base : Addr} {s t : CPU}
    (sp : t.reg 2#5 = s.reg 2#5 - 272#64)
    (old : ScalarFixedResources (subgroupBase base) (subgroupTemplate s))
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p) :
    ScalarFixedResources (subgroupBase base) t := by
  let b := subgroupBase base
  let oldSeed := scalarSeed b (subgroupTemplate s)
  let newSeed := scalarSeed b t
  have spEq : t.reg 2#5 = (subgroupTemplate s).reg 2#5 := sp.trans (subgroup_template_stack s).symm
  have pc : newSeed.pc = oldSeed.pc := rfl
  have stk : newSeed.reg 2#5 = oldSeed.reg 2#5 := by
    simp (config := {decide := true}) [newSeed, oldSeed, scalarSeed, scalarAnchor, Crypto.RISCV64.reg_put, spEq]
  have frame : BlsG1InSubgroup.RISCV64.fullStack t =
      BlsG1InSubgroup.RISCV64.fullStack (subgroupTemplate s) := by
    simp only [BlsG1InSubgroup.RISCV64.fullStack, spEq]
  have fixed (p : Addr) (hit : scalarFixed oldSeed p) : newSeed.mem.cells p = oldSeed.mem.cells p :=
    cells p (.inl ((scalar_fixed_pc oldSeed (scalarAnchor b s) rfl p).mp hit))
  obtain ⟨loaded, grants⟩ := fixed_loaded pc (fun p hit => fixed p (.inl hit)) old.loaded old.grants
  have inf := fixed_infinity pc stk (fun p hit => fixed p (.inr (.inl hit))) old.infinity
  have children := fixed_children pc stk fixed loaded grants old.children
  have images := images_public newSeed oldSeed pc
  have places (r : Image) : ChunkCodePlacement ((imagesAt newSeed).bytes r) ((imagesAt newSeed).address r) newSeed.mem := by
    have place := old.placement r
    exact ⟨by rw [images]; exact place.window, grants.executable r, by rw [images]; exact place.packed⟩
  have poolCells : RegionCells (scalarLiteral b) (subgroupTemplate s) t :=
    fun p h => cells p (.inr (.inl h))
  refine ⟨loaded, grants, inf, children, places, poolCells.readable old.scalar,
    frame.symm ▸ old.scalarApart, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h stack
    exact old.apart p ((scalar_fixed_pc newSeed oldSeed pc p).mp h) (frame ▸ stack)
  · rw [frame]
    simpa only [entryLiteral, pc] using old.infinityApart
  · intro op
    rw [frame]
    have oldPool := old.poolApart op
    cases op <;> exact oldPool
  · rw [frame]
    exact old.oneApart
  · intro r
    rw [frame]
    have oldCode := old.codeApart r
    cases r <;> exact oldCode

end Crypto.BlsKeyValidatePoint.RISCV64
