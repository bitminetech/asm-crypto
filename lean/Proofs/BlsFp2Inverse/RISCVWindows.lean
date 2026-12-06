import Proofs.BlsFp2Inverse.RISCVSegments
import Proofs.RISCV64.RegionPermissions

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access InRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)

theorem temporary_end {base : Addr} (c : Invocation base) :
    (layout c.cpu).temporary.toNat + 128 = (c.cpu.reg 2).toNat := by
  exact frame_base_end _ _ (by have h := c.stackAvailable; change 1248 ≤ _ at h; omega)

theorem temporary_aligned {base : Addr} (c : Invocation base) :
    (layout c.cpu).temporary.toNat % 8 = 0 := by
  have h := c.stackAligned
  have finishes := temporary_end c
  omega

theorem stack_aligned {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have h := c.stackAligned
  have fin : (frame c.cpu).base.toNat + 1248 = (c.cpu.reg 2).toNat :=
    frame_base_end _ _ c.stackAvailable
  omega

theorem slot_bytes (l : Layout) (slot : Slot) : (slot.area l).bytes = 48 := by
  cases slot <;> rfl

theorem slot_aligned {base : Addr} (c : Invocation base) (slot : Slot) (tracked : slot.tracked) :
    (slot.area (layout c.cpu)).base.toNat % 8 = 0 := by
  have aligned {start : Addr} {n : Nat} (startAligned : start.toNat % 8 = 0) (offset : n = 0 ∨ n = 48) :
      (start + BitVec.ofNat 64 n).toNat % 8 = 0 := by
    have h : (8 : Nat) ∣ 2^64 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ h]
    rcases offset with rfl | rfl <;> omega
  cases slot with
  | input => exact aligned c.input.aligned tracked
  | output => exact aligned c.output.aligned tracked
  | temporary => exact aligned (temporary_aligned c) tracked

theorem range_read {m : Arm64.Memory} {r : Region} (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (rights : ∀ p, r.Contains p → m.canRead p 1 = true) : ReadWindow r m := by
  intro off div fits
  have inside : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fits, div, rfl⟩
  apply inside.permitted_read aligned
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
    caller_region_read m r valid rights 0 r.bytes (by omega)

theorem range_write {m : Arm64.Memory} {r : Region} (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (rights : ∀ p, r.Contains p → m.canWrite p 1 = true) : WriteWindow r m := by
  intro off div fits
  have inside : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fits, div, rfl⟩
  apply inside.permitted_write aligned
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
    caller_region_write m r valid rights 0 r.bytes (by omega)

theorem read_slot {base : Addr} (c : Invocation base) (slot : Slot) (tracked : slot.tracked) :
    ReadWindow (slot.area (layout c.cpu)) c.cpu.mem := by
  refine range_read (slot_valid (valid_layout c) slot tracked) (slot_aligned c slot tracked) ?_
  intro p inside
  have h := slot_inside (valid_layout c) slot tracked p inside
  cases slot with
  | input => exact c.readInput p h
  | output => exact c.readOutput p h
  | temporary => exact c.readStack p (temp_inside c p h)

theorem write_slot {base : Addr} (c : Invocation base) (site : Site) :
    WriteWindow (site.destination.area (layout c.cpu)) c.cpu.mem := by
  have track := tracked_destination site
  refine range_write (slot_valid (valid_layout c) site.destination track) (slot_aligned c _ track) ?_
  intro p inside
  have h := slot_inside (valid_layout c) site.destination track p inside
  cases site
  case squareReal => exact c.writeStack p (temp_inside c p h)
  case squareImag => exact c.writeStack p (temp_inside c p h)
  case invertNorm => exact c.writeStack p (temp_inside c p h)
  case imagMagnitude => exact c.writeStack p (temp_inside c p h)
  all_goals exact c.writeOutput p h

theorem stack_read {base : Addr} (c : Invocation base) :
    ReadWindow (frame c.cpu) c.cpu.mem := range_read (frame_valid c) (stack_aligned c) c.readStack

theorem stack_write {base : Addr} (c : Invocation base) :
    WriteWindow (frame c.cpu) c.cpu.mem := range_write (frame_valid c) (stack_aligned c) c.writeStack

theorem permitted_after {bytes : List (Array UInt8)} {address : Addr} {s t : CPU}
    {trace : List (List Access)}
    (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes address s trace t)
    (a : Access) (rights : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact rights
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a rights)

end Crypto.BlsFp2Inverse.RISCV64
