import Proofs.Ed25519ScalarReduce.ARMAddition

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

theorem Invocation.save_area_valid {base : Addr} (call : Invocation base) :
    (savedFrame call.cpu).Valid := by
  rw [saved_frame_slice]
  exact regionSlice_valid _ _ _ call.stack.valid (by change 128 + 96 ≤ 224; decide)

theorem Invocation.save_area_inside {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (savedFrame call.cpu).Contains p) : (localsRegion call.cpu).Contains p := by
  rw [saved_frame_slice] at inside
  exact regionSlice_inside _ _ _ call.stack.valid (by change 128 + 96 ≤ 224; decide) p inside

theorem Invocation.save_outside_slot {base : Addr} (call : Invocation base) (off : Nat) (fits : off + 32 ≤ 128)
    (p : Addr) (inside : (savedFrame call.cpu).Contains p) : ¬ (stackSlot call.cpu off).Contains p := by
  rw [saved_frame_slice] at inside
  exact fun hit => regionSlices_disjoint _ off 32 128 96 call.stack.valid fits
    (by change 128 + 96 ≤ 224; decide) p ⟨hit, inside⟩

theorem Invocation.snapshots_keep_saved {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (savedFrame call.cpu).Contains p) :
    (afterSnapshots call.cpu).mem.cells p = (frameMem call.cpu 96).cells p := by
  have untouched (off : Nat) (fits : off + 32 ≤ 128) :
      32 ≤ (p - (stackSlot call.cpu off).base).toNat := by
    have valid := regionSlice_valid (localsRegion call.cpu) off 32 call.stack.valid (by
      change off + 32 ≤ 224
      omega)
    exact caller_outside_delta _ valid p (call.save_outside_slot off fits p inside)
  have low := untouched 0 (by decide)
  have high := untouched 32 (by decide)
  rw [← call.low_copy_cursors.2] at low
  rw [← call.high_copy_cursors.2] at high
  exact (copied_outside (afterLow call.cpu) 32 call.second_snapshot_grants p high).trans
    ((copied_outside (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide)) p low).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) call.before_copy_pointer.2.2.2.2.2.2.1))

theorem Invocation.write_keeps_saved {base : Addr} (call : Invocation base) (m : Arm64.Memory)
    (words : Words) (off : Nat) (fits : off + 32 ≤ 128) (p : Addr)
    (inside : (savedFrame call.cpu).Contains p) :
    (writeLimbs m ((localsRegion call.cpu).base + BitVec.ofNat 64 off) words).cells p = m.cells p :=
  write_slot_outside call m words off (by omega) p (call.save_outside_slot off fits p inside)

theorem Invocation.addition_keeps_saved {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (savedFrame call.cpu).Contains p) :
    (afterAddition call.cpu).mem.cells p = (frameMem call.cpu 96).cells p := by
  obtain ⟨low, lower⟩ := call.lower_result
  obtain ⟨high, upper⟩ := call.upper_result
  obtain ⟨_, _, memory, _, _, _⟩ := call.addition_native_call
  calc
    (afterAddition call.cpu).mem.cells p = (afterUpperMultiply call.cpu).mem.cells p := by
      rw [memory]
      simpa only [BitVec.add_zero] using
        (call.write_keeps_saved (afterUpperMultiply call.cpu).mem _ 0 (by decide) p inside)
    _ = (afterFirstMultiply call.cpu).mem.cells p := by
      rw [upper.memory]
      exact call.write_keeps_saved _ high 96 (by decide) p inside
    _ = (afterSnapshots call.cpu).mem.cells p := by
      rw [lower.memory]
      exact call.write_keeps_saved _ low 64 (by decide) p inside
    _ = (frameMem call.cpu 96).cells p := call.snapshots_keep_saved p inside

end Crypto.Ed25519.ScalarReduce.ARM64
