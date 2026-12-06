import Proofs.BlsG1AddAffine.X86LeafWindows
import Proofs.BlsG1AddAffine.X86Montgomery

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.BlsFpMul.X86_64 (pushed savedBase savedMemory pushed_memory wordsAt)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem spill_valid {base : Val} (c : Invocation base) : (layout c.cpu).spill.Valid := by
  rw [spill_slice]
  exact slice_valid _ 544 64 c.stackValid (by change 608 ≤ 1288; decide) (by decide)

theorem saved_base {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) : savedBase s = (layout c.cpu).spill.base := by
  rw [savedBase, atLeaf.stack]
  change c.cpu.regs.get .rsp-680#64-8#64-56#64 = c.cpu.regs.get .rsp-744#64
  bv_omega

theorem saved_region {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) : Crypto.BlsFpMul.X86_64.stackRegion s = (layout c.cpu).spill := by
  unfold Crypto.BlsFpMul.X86_64.stackRegion
  rw [saved_base c atLeaf]
  rfl

private theorem write_spill {base : Val} (c : Invocation base) (m : Arm64.Memory) (i : Nat)
    (fits : i+8 ≤ 64) (p w : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    (m.write64 ((layout c.cpu).spill.base+BitVec.ofNat 64 i) w).cells p = m.cells p := by
  apply write64_cells_outside
  have region := slice_valid _ i 8 (spill_valid c) fits (by decide)
  apply caller_outside_delta _ region
  intro h
  exact away (slice_inside _ i 8 (spill_valid c) fits (by decide) _ h)

theorem pushed_frame {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    (byteView (pushed s).mem).cells p = (byteView s.mem).cells p := by
  rw [pushed_memory, savedMemory, saved_base c atLeaf]
  simp only [byteView_write64]
  have keep (m : Arm64.Memory) (i : Nat) (fits : i+8 ≤ 64) (w : Val) :=
    write_spill c m i fits p w away
  have zero (m : Arm64.Memory) (w : Val) :
      (m.write64 (layout c.cpu).spill.base w).cells p = m.cells p := by
    simpa only [BitVec.add_zero] using keep m 0 (by decide) w
  rw [zero, keep _ 8 (by decide), keep _ 16 (by decide), keep _ 24 (by decide),
    keep _ 32 (by decide), keep _ 40 (by decide), keep _ 48 (by decide)]

theorem pushed_word {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (r : Region) (valid : r.Valid)
    (apart : (layout c.cpu).spill.Disjoint r) (i : Nat) (fits : i+8 ≤ r.bytes) :
    (pushed s).mem.readSize .q (r.base+BitVec.ofNat 64 i) =
      s.mem.readSize .q (r.base+BitVec.ofNat 64 i) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply pushed_frame c atLeaf
  intro h
  apply apart _ ⟨h, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)

theorem pushed_words {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (r : Region) (valid : r.Valid)
    (apart : (layout c.cpu).spill.Disjoint r) (full : 48 ≤ r.bytes) :
    wordsAt (pushed s).mem r.base = wordsAt s.mem r.base := by
  have keep (i : Nat) (fits : i+8 ≤ 48) := pushed_word c atLeaf r valid apart i (by omega)
  have zero := keep 0 (by decide)
  change (pushed s).mem.readSize .q (r.base+0#64) = s.mem.readSize .q (r.base+0#64) at zero
  simp only [BitVec.add_zero] at zero
  simp only [wordsAt, zero, keep 8 (by decide), keep 16 (by decide), keep 24 (by decide),
    keep 32 (by decide), keep 40 (by decide)]

end Crypto.BlsG1AddAffine.X86_64
