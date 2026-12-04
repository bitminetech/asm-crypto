import Proofs.X25519Invert.ARM64Regions

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (savedFrame)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.ARM64 (nthWord)

theorem storeWords_eq (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by simp [storeWords, writeWords, nthWord]

theorem readWords_of_cells {a b : Arm64.Memory} {p : BitVec 64}
    (cells : ∀ n : Nat, n < 32 → a.cells (p + BitVec.ofNat 64 n) = b.cells (p + BitVec.ofNat 64 n)) :
    readWords a p = readWords b p := by
  have each (n : Nat) (fits : n + 8 ≤ 32) :
      a.read64 (p + BitVec.ofNat 64 n) = b.read64 (p + BitVec.ofNat 64 n) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by have := j.isLt; omega)
  have zero := each 0 (by decide)
  have eight := each 8 (by decide)
  have sixteen := each 16 (by decide)
  have twentyFour := each 24 (by decide)
  change a.read64 (p + 0#64) = b.read64 (p + 0#64) at zero
  rw [BitVec.add_zero] at zero
  change a.read64 (p + 8) = b.read64 (p + 8) at eight
  change a.read64 (p + 16) = b.read64 (p + 16) at sixteen
  change a.read64 (p + 24) = b.read64 (p + 24) at twentyFour
  simp only [readWords, zero, eight, sixteen, twentyFour]

theorem initial_input (s : Arm64.State) (r : EntryRegions s) :
    readWords (frameMem s 96#64) (s.readReg64 .x1) = readWords s.mem (s.readReg64 .x1) := by
  let saved := stackRegion s.sp 96
  have stackValid := stackRegion_valid s.sp 224 r.available
  have savedValid : saved.Valid := stackRegion_valid _ _ (by have := r.available; omega)
  have slice : regionSlice (stackRegionOf s) 128 96 = saved := stackRegion_slice _ _ _ _ (by decide)
  apply readWords_of_cells
  intro n hn
  unfold frameMem
  apply writeWords_outside
  change 96 ≤ ((s.readReg64 .x1 + BitVec.ofNat 64 n) - saved.base).toNat
  apply caller_outside_delta _ savedValid
  intro inside
  have onStack := regionSlice_inside (stackRegionOf s) 128 96 stackValid (by change 128 + 96 ≤ 224; decide) _ (slice ▸ inside)
  exact r.sourceApart _ ⟨onStack, caller_region_contains_offset _ r.sourceValid n hn⟩

theorem entry_value (s : Arm64.State) (r : EntryRegions s) :
    let out := runDecoded entry s
    savedInput out = readWords s.mem (s.readReg64 .x1) ∧
    EthLib.Base.ByteOrder.ofLE (accumulator out).bytes = 1 := by
  let out := runDecoded entry s
  let copied := readWords (frameMem s 96#64) (s.readReg64 .x1)
  let one : Words := ⟨1, 0, 0, 0⟩
  have mem := (entry_effect s (initial_save s r) (initial_initialize s r)).2.1
  have oneValue : EthLib.Base.ByteOrder.ofLE one.bytes = 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · unfold savedInput
    rw [mem, ← initial_input s r]
    calc
      _ = readWords (storeWords (frameMem s 96#64) out.sp copied) out.sp := by
        apply readWords_of_cells
        intro n hn
        rw [storeWords_eq]
        apply writeWords_outside
        rw [translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat n 64, Nat.mod_eq_of_lt (by omega : n < 2^64)]
        change 32 ≤ (2^64 - 32 + n) % 2^64
        rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + n < 2^64)]
        omega
      _ = copied := read_store _ _ _
  · unfold accumulator
    rw [mem, read_store]
    exact oneValue

end Crypto.X25519.Invert.ARM64
