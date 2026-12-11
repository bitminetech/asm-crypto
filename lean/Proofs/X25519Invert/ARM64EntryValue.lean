import Proofs.X25519Invert.ARM64Regions

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (savedFrame)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

theorem initial_input (s : Arm64.State) (r : EntryRegions s) :
    readWords (frameMem s 96#64) (s.readReg64 .x0) = readWords s.mem (s.readReg64 .x0) := by
  let saved := stackRegion s.sp 96
  have stackValid := stackRegion_valid s.sp 224 r.available
  have savedValid : saved.Valid := stackRegion_valid _ _ (by have := r.available; omega)
  have slice : regionSlice (stackRegionOf s) 128 96 = saved := stackRegion_slice _ _ _ _ (by decide)
  apply readWords_of_cells
  intro n hn
  unfold frameMem
  apply writeWords_outside
  change 96 ≤ ((s.readReg64 .x0 + BitVec.ofNat 64 n) - saved.base).toNat
  apply caller_outside_delta _ savedValid
  intro inside
  have onStack := regionSlice_inside (stackRegionOf s) 128 96 stackValid (by change 128 + 96 ≤ 224; decide) _ (slice ▸ inside)
  exact r.sourceApart _ ⟨onStack, caller_region_contains_offset _ r.sourceValid n hn⟩

theorem entry_value (s : Arm64.State) (r : EntryRegions s) :
    let out := runDecoded entry s
    savedInput out = readWords s.mem (s.readReg64 .x0) ∧
      EthLib.Base.ByteOrder.ofLE (accumulator out).bytes = 1 := by
  obtain ⟨sp, mem, _, _, _, _, source⟩ := entry_effect s (initial_save s r) (initial_initialize s r)
  have stackValid := stackRegion_valid s.sp 224 r.available
  have accumSlice := stackRegion_slice s.sp 224 96 32 (by decide)
  have accumBase : (regionSlice (stackRegionOf s) 96 32).base =
      (runDecoded entry s).sp + 32#64 := by
    rw [sp, show regionSlice (stackRegionOf s) 96 32 = _ from accumSlice]
    unfold savedFrame
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_⟩
  · unfold savedInput
    rw [source, ← initial_input s r, mem, storeWords_eq]
    apply readWords_of_cells
    intro n hn
    apply writeWords_outside
    rw [← accumBase]
    apply caller_outside_delta _ (regionSlice_valid _ 96 32 stackValid (by change 96 + 32 ≤ 224; decide))
    intro inside
    exact r.sourceApart _ ⟨regionSlice_inside _ 96 32 stackValid (by change 96 + 32 ≤ 224; decide) _ inside,
      caller_region_contains_offset _ r.sourceValid _ hn⟩
  · unfold accumulator
    rw [mem, read_store]
    decide +kernel

end Crypto.X25519.Invert.ARM64
