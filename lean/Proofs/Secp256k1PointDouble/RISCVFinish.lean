import Proofs.Secp256k1PointDouble.RISCVPrepare

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Poly1305.RISCV64 (callerLeave data_grants_of_events execute_grants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem replay_permissions {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (path : Replay bytes base s events t) (p : Addr) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n ∧ (s.mem.canRead p n = true → t.mem.canRead p n = true) := by
  induction path with
  | nil => exact ⟨rfl, id⟩
  | @step s t op events _ _ _ ih =>
    have current : (op.step s).mem.canWrite p n = s.mem.canWrite p n ∧
        (s.mem.canRead p n = true → (op.step s).mem.canRead p n = true) := by
      cases op with
      | core op => exact op.memory_grants s p n
      | loadUnsignedWord | setIfZero | xorImmediate => exact ⟨rfl, id⟩
      | branchNonnegative =>
        simp only [Crypto.AES128CTR.RISCV64.Op.step]
        split <;> exact ⟨rfl, id⟩
    exact ⟨ih.1.trans current.1, fun read => ih.2 (current.2 read)⟩

theorem Native.permissions {base : Addr} {s t : CPU} {events} (path : Native base s events t)
    (p : Addr) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n ∧ (s.mem.canRead p n = true → t.mem.canRead p n = true) := by
  induction path with
  | nil => exact ⟨rfl, id⟩
  | segment run => exact replay_permissions run p n
  | append _ _ h g => exact ⟨g.1.trans h.1, fun permitted => g.2 (h.2 permitted)⟩

theorem arithmetic_stack {base : Addr} {s t : CPU} (initial : CallerWords base s (loadPoint s))
    (run : CallSequence base (List.finRange 18) (loadPoint s) t) : t.reg 2#5 = s.reg 2#5 - 400#64 :=
  (call_registers run).1.trans initial.part

theorem output_source {base : Addr} {s t : CPU} (initial : CallerWords base s (loadPoint s))
    (run : CallSequence base (List.finRange 18) (loadPoint s) t) :
    source copyOut t = regionSlice (reserved s) 224 96 := by
  unfold source copyOut reserved
  have stack : t.reg 2 = s.reg 2#5 - 400#64 := arithmetic_stack initial run
  rw [stack, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change Region.mk (s.reg 2#5 - 400#64 + 192#64) 96 = Region.mk (s.reg 2#5 - 208#64) 96
  congr 1
  bv_omega

theorem output_destination {base : Addr} {s t : CPU} (initial : CallerWords base s (loadPoint s))
    (run : CallSequence base (List.finRange 18) (loadPoint s) t) :
    destination copyOut t = outputBuffer s := by
  unfold destination copyOut outputBuffer
  have addr : t.reg 9 = s.reg 11#5 := (call_registers run).2.trans initial.point
  rw [addr]
  simp

structure OutputGeometry (s t : CPU) : Prop where
  validSource : (source copyOut t).Valid
  validDest : (destination copyOut t).Valid
  apart : (destination copyOut t).Disjoint (source copyOut t)
  savedSeparate : (destination copyOut t).Disjoint (savedRegion s)
  savedSlots : ∀ j : Slot, j.val ≠ 9 → (slotRegion (loadPoint s) j).Disjoint (savedRegion s)
  savedScratch : (scratch (loadPoint s)).Disjoint (savedRegion s)

theorem output_geometry {base : Addr} {s t : CPU} (c : Invocation base s) (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base (List.finRange 18) (loadPoint s) t) : OutputGeometry s t := by
  have savedInside := regionSlice_inside (reserved s) 320 104 c.stackWrite.valid (by change _ ≤ 432; decide)
  have sourceInside := regionSlice_inside (reserved s) 224 96 c.stackWrite.valid (by change _ ≤ 432; decide)
  have swapped : (outputBuffer s).Disjoint (reserved s) := fun p h => c.stackOutput p ⟨h.2, h.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [output_source ready run]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 432; decide)
  · rw [output_destination ready run]
    exact c.output.valid
  · rw [output_destination ready run, output_source ready run]
    exact disjoint_subsets swapped (fun _ h => h) sourceInside
  · rw [output_destination ready run, saved_slice]
    exact disjoint_subsets swapped (fun _ h => h) savedInside
  · intro j h
    rw [local_slot ready j h, saved_slice]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (slot_within j h) (by change _ ≤ 432; decide)
  · rw [scratch_slot ready, saved_slice]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (by change _ ≤ 432; decide)

theorem output_grants {base : Addr} {s t : CPU} (c : Invocation base s) (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base (List.finRange 18) (loadPoint s) t) :
    Crypto.Poly1305.RISCV64.DataGrants outputCopies t ∧
      Crypto.Poly1305.RISCV64.DataGrants (callerLeave 288) (storePoint t) := by
  obtain ⟨_, native⟩ := arithmetic_linked run
  have reads : Readable t.mem (reserved s) := ⟨ready.stackRead.valid, fun p inside =>
    (native.permissions p 1).2 (ready.stackRead.read p inside)⟩
  have writes : Writable t.mem (outputBuffer s) := ⟨ready.output.valid, fun p inside =>
    (native.permissions p 1).1.trans (ready.output.write p inside)⟩
  have copied := store_point_effect t (output_geometry c ready run).validSource (output_geometry c ready run).validDest
    (output_geometry c ready run).apart
  have finalStack : (storePoint t).reg 2#5 = s.reg 2#5 - 400#64 :=
    (copied.registers 2 (by decide)).trans (arithmetic_stack ready run)
  refine ⟨?_, ?_⟩
  · rw [← output_copy_shape]
    apply copy_grants
    · intro k fit
      rw [output_source ready run]
      change (Access.read ((reserved s).base + BitVec.ofNat 64 224 + BitVec.ofNat 64 (8 * k)) .double).permitted _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact read64_granted _ _ reads c.frame_aligned _ (by omega) (by change _ ≤ 432; omega)
    · intro k fit
      rw [output_destination ready run]
      exact write64_granted _ _ writes c.outputAligned (8 * k) (by omega) (by change _ ≤ 96; omega)
  · apply data_grants_of_events
    rw [close_data]
    intro access member
    obtain ⟨slot, included, rfl⟩ := List.mem_map.mp member
    rw [finalStack, frame_addr]
    have visible : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have bound := visible slot included
    have fresh : Readable (storePoint t).mem (reserved s) := ⟨reads.valid, fun p inside =>
      (execute_grants outputCopies t p 1).2 (reads.read p inside)⟩
    exact read64_granted _ _ fresh c.frame_aligned _ (by omega) (by change _ ≤ 432; omega)

end Crypto.Secp256k1.PointDouble.RISCV64
