import Proofs.KzgRootsOfUnity.Qualified.RISCVLoop

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.Kzg.FrPow.RISCV64 (framed)

theorem first_saved {base : Addr} {entry preparedState convertedState child withRoot out : CPU} {order : Nat}
    (c : ScopedInvocation base entry order) (two : 2 ≤ order)
    (prepared : Prepared base entry preparedState order)
    (converted : Converted base entry preparedState convertedState)
    (powered : Powered base entry child withRoot order)
    (first : FirstValue base entry withRoot out order) (sameMemory : child.mem = convertedState.mem) :
    ∀ p, (savedArea entry).Contains p → out.mem.cells p = (Crypto.Kzg.FrPow.RISCV64.framed 80 entry).mem.cells p := by
  intro p inSaved
  have inStack := regionSlice_inside _ _ _ c.stack_valid (by change 368 + 104 ≤ 480; decide) p inSaved
  have noDest : ¬(element (entry.reg 11#5) 0).Contains p :=
    fun h => c.stackTable p ⟨inStack, element_contains c.tableValid (by omega) h⟩
  have apart (off n : Nat) (before : off + n ≤ 368) :
      ¬(regionSlice (stackArea entry) off n).Contains p :=
    fun h => regionSlices_disjoint _ off n 368 104 c.stack_valid before
      (by change 368 + 104 ≤ 480; decide) p ⟨h, inSaved⟩
  have childMemory := powered.frame p (apart 0 288 (by decide)) (apart 320 32 (by decide))
  rw [sameMemory] at childMemory
  refine (first.frame p noDest).trans (childMemory.trans ((converted.frame p (apart 64 224 (by decide)) noDest).trans ?_))
  obtain ⟨words, prepMem⟩ := prepared.memory
  rw [prepMem]
  have extra : (⟨locals entry + 64#64, 8⟩ : Region) = regionSlice (stackArea entry) 352 8 := by
    rw [stackArea, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    change (⟨entry.reg 2#5 - 192#64 + 64#64, 8⟩ : Region) = ⟨entry.reg 2#5 - 128#64, 8⟩
    rw [show 192#64 = 128#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have genValid := regionSlice_valid _ _ _ c.stack_valid (by change 352 + 8 ≤ 480; decide)
  have expValid := regionSlice_valid _ _ _ c.stack_valid (by change 288 + 32 ≤ 480; decide)
  have genDelta := caller_outside_delta _ (extra.symm ▸ genValid) p (fun h => apart 352 8 (by decide) (extra ▸ h))
  have expDelta := caller_outside_delta _ ((exponent_slice entry).symm ▸ expValid) p
    (fun h => apart 288 32 (by decide) (exponent_slice entry ▸ h))
  exact (write64_cells_outside _ _ _ _ genDelta).trans (writeWords_outside _ _ _ 4 p expDelta)


theorem start_loop {base : Addr} {entry : CPU} {order : Nat}
    (c : ScopedInvocation base entry order) :
    ∃ out, LoopStart base entry out order 1 := by
  obtain ⟨k, lower, upper, rfl⟩ := c.validOrder
  have two : 2 ≤ 2 ^ k := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) lower
    exact h
  obtain ⟨preparedState, prepared, _⟩ := prepare_exponent c lower upper
  obtain ⟨convertedState, converted⟩ := run_generator c prepared
  obtain ⟨child, args, table, size, sameMemory, ⟨events, entryBudget, path⟩, _⟩ := enter_power c prepared converted
  obtain ⟨withRoot, powered⟩ := run_power c path args table size
  obtain ⟨_, rootBudget, rootPath⟩ := powered.trace
  obtain ⟨out, first⟩ := first_value c (by rw [List.length_append]; omega) (path.append rootPath) powered two
  exact ⟨out, first.loop_start (first_saved c two prepared converted powered first sameMemory)⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
