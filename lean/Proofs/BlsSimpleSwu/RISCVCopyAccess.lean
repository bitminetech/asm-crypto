import Proofs.BlsSimpleSwu.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

variable {base : Addr} {s : CPU} {c : Invocation base} {off : Nat}

theorem scratch_region (s : CPU) (off count : Nat) :
    copiedRegion (workingStack s + BitVec.ofNat 64 off) count = scratch s off (8*count) := by
  rw [← scratch_base s off (8 * count)]
  rfl

theorem trial_access (h : LocalState base c.cpu s off) : CopyAccess false s := by
  have src : copySource false s = workingStack c.cpu + 288#64 := by
    unfold copySource; rw [h.cursor.stack]; rfl
  have dst : copyTarget false s = workingStack c.cpu + 480#64 := by
    unfold copyTarget; rw [h.cursor.stack]; rfl
  constructor
  · rw [src, scratch_region]
    exact local_valid c.toResources 1840 96 (by decide)
  · rw [dst, scratch_region]
    exact local_valid c.toResources 2032 96 (by decide)
  · rw [src, dst, scratch_region, scratch_region]
    have disjoint := local_disjoint c.toResources 1840 96 2032 96 (by decide) (by decide)
    exact fun p hit => disjoint p ⟨hit.2, hit.1⟩
  · intro n bound
    change n < 12 at bound
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.context.access _ (work_read c.toResources _ (by omega) (by omega))
  · intro n bound
    change n < 12 at bound
    rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.context.access _ (work_write c.toResources _ (by omega) (by omega))

theorem point_access (h : LocalState base c.cpu s off) : CopyAccess true s := by
  have src : copySource true s = workingStack c.cpu + 480#64 := by
    unfold copySource; rw [h.cursor.stack]; rfl
  have dst : copyTarget true s = (output c.cpu).base := h.cursor.outputPointer
  constructor
  · rw [src, scratch_region]
    exact local_valid c.toResources 2032 192 (by decide)
  · rw [dst]; exact c.outputWindow.extent
  · rw [src, dst, scratch_region]
    exact fun p hit => c.stackOutput p ⟨local_inside c.toResources 2032 192 (by decide) hit.2, hit.1⟩
  · intro n bound
    change n < 24 at bound
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.context.access _ (work_read c.toResources _ (by omega) (by omega))
  · intro n bound
    change n < 24 at bound
    rw [dst]
    apply h.context.access
    apply write_region _ _ c.outputWindow.extent c.writeOutput
    · change 8 * n + 8 ≤ 192; omega
    · exact c.outputWindow.aligned
    · change (8 * n) % 8 = 0; omega

theorem CopyAccess.outside {point : Bool} (h : CopyAccess point s) (p : Addr)
    (away : ¬(copiedRegion (copyTarget point s) (words point)).Contains p) :
    (copied point s).mem.cells p = s.mem.cells p := by
  rw [h.done.memory, copyWords]
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ h.writeValid p away)

theorem trial_state (h : LocalState base c.cpu s 234) {events : List (List Access)}
    (path : Replay base s events (copied false s)) :
    LocalState base c.cpu (copied false s) 262 := by
  have hcopy := trial_access (c := c) h
  have a := hcopy.done
  apply h.advance _ path.permissions path.read
  · intro p away
    apply hcopy.outside
    intro hit
    have dst : copyTarget false s = workingStack c.cpu + 480#64 := by
      unfold copyTarget; rw [h.cursor.stack]; rfl
    rw [dst, scratch_region] at hit
    exact away (Crypto.HMACSHA256.regionSlice_subset _ 2032 96 0 2432
      (frame_valid c.toResources) (by decide) (by decide) (by change 0 + 2432 ≤ 2544; decide) p hit)
  · refine ⟨?_, a.stack.trans h.cursor.stack, a.output.trans h.cursor.outputPointer,
      a.input.trans h.cursor.inputPointer, a.table.trans h.cursor.table⟩
    rw [a.pc,h.cursor.pc,BitVec.add_assoc]; rfl

#print axioms scratch_region
#print axioms trial_access
#print axioms point_access
#print axioms CopyAccess.outside
#print axioms trial_state

end Crypto.BlsSimpleSwu.RISCV64
