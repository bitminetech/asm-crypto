import Proofs.KzgRootsOfUnity.Qualified.X86Loop

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)

theorem first_saved {base : Val} {entry preparedState convertedState child withRoot out : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) (two : 2 ≤ order)
    (prepared : Prepared c preparedState)
    (converted : Converted base c.authority entry preparedState convertedState)
    (powered : Powered base c.authority entry child withRoot order)
    (first : FirstValue c withRoot out)
    (childMem : child.mem = convertedState.mem.writeSize .q (childStack entry) (base + 0x76#64)) :
    ∀ p, (savedArea entry).Contains p → out.mem.read p = (afterRootFrame entry).mem.read p := by
  intro p inSaved
  have inStack := regionSlice_inside _ _ _ c.stackValid (by change 280 + 48 ≤ 328; decide) p inSaved
  have noDest : ¬(element (entry.regs.get .rsi) 0).Contains p :=
    fun h => c.stackTable p ⟨inStack, element_contains c.tableValid (by omega) h⟩
  have apart (off n : Nat) (before : off + n ≤ 280) :
      ¬(regionSlice (stackArea entry) off n).Contains p :=
    fun h => regionSlices_disjoint _ off n 280 48 c.stackValid before
      (by change 280 + 48 ≤ 328; decide) p ⟨h, inSaved⟩
  have poweredMem := powered.frame p (apart 0 200 (by decide)) (apart 240 32 (by decide))
  have linkValid := regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
  have linkDelta := caller_outside_delta _ ((linkage_slice entry).symm ▸ linkValid) p
    (fun h => apart 200 8 (by decide) (linkage_slice entry ▸ h))
  have calledMem : child.mem.read p = convertedState.mem.read p := by
    rw [childMem]
    exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ linkDelta
  exact (read8_of_cell p (first.frame p noDest)).trans
    (poweredMem.trans (calledMem.trans ((converted.frame p (apart 64 136 (by decide)) noDest).trans
      (prepared.saves p inSaved))))


theorem start_loop {base : Val} {entry : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) :
    ∃ out, LoopStart c out 1 := by
  obtain ⟨k, lower, upper, rfl⟩ := c.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  obtain ⟨preparedState, prepared⟩ := prepare_exponent c lower upper
  obtain ⟨convertedState, converted⟩ := run_generator c prepared
  obtain ⟨child, args, link, table, size, words, childMem, ⟨events, entryBudget, path⟩, _⟩ := enter_power c prepared converted
  obtain ⟨withRoot, powered⟩ := run_power c path args link table size words
  obtain ⟨_, rootBudget, rootPath⟩ := powered.trace
  obtain ⟨out, first⟩ := first_value c (by rw [List.length_append]; omega) (path.append rootPath) powered two
  exact ⟨out, first.loop_start (first_saved c two prepared converted powered first childMem)⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
