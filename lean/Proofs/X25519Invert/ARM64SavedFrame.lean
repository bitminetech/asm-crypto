import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (savedFrame)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_outside read64_eq_of_cells)

private theorem distance (x y : BitVec 64) (n offset : Nat)
    (link : y + BitVec.ofNat 64 offset = x) (fits : offset + n < 2^64) :
    ((x + BitVec.ofNat 64 n) - y).toNat = offset + n := by
  rw [← link, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits]

private theorem saved_local_delta (s : Arm64.State) (n : Nat) (hn : n < 96) :
    let localSP := savedFrame s - 64#64
    32 ≤ (savedFrame s + BitVec.ofNat 64 n - localSP).toNat ∧
    OutsideBody localSP (savedFrame s + BitVec.ofNat 64 n) := by
  dsimp only
  let loc := savedFrame s - 64#64
  have source : loc + 64#64 = savedFrame s := BitVec.sub_add_cancel _ _
  have accum : loc + 32#64 + 32#64 = savedFrame s := by
    rw [BitVec.add_assoc]
    exact source
  have scratch : loc - 64#64 + 128#64 = savedFrame s := by
    rw [← source]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change 32 ≤ (savedFrame s + BitVec.ofNat 64 n - loc).toNat ∧
    64 ≤ (savedFrame s + BitVec.ofNat 64 n - (loc - 64#64)).toNat ∧
    32 ≤ (savedFrame s + BitVec.ofNat 64 n - (loc + 32#64)).toNat
  rw [distance _ _ n 64 source (by omega), distance _ _ n 128 scratch (by omega),
    distance _ _ n 32 accum (by omega)]
  omega

private theorem saved_inside (s : Arm64.State) (r : EntryRegions s) (n : Nat) (hn : n < 96) :
    (stackRegionOf s).Contains (savedFrame s + BitVec.ofNat 64 n) := by
  have valid := stackRegion_valid s.sp 224 r.available
  have slice : regionSlice (stackRegionOf s) 128 96 = stackRegion s.sp 96 := stackRegion_slice _ _ _ _ (by decide)
  have insideSaved : (stackRegion s.sp 96).Contains (savedFrame s + BitVec.ofNat 64 n) :=
    caller_region_contains_offset _ (stackRegion_valid _ _ (by have := r.available; omega)) n hn
  exact regionSlice_inside (stackRegionOf s) 128 96 valid (by change 128 + 96 ≤ 224; decide) _ (slice ▸ insideSaved)

theorem saved_frame (s out : Arm64.State) (r : EntryRegions s)
    (body : BodyFrame (runDecoded entry s) out) : SavedFrame s out := by
  let head := runDecoded entry s
  obtain ⟨sp, mem, destination, _, _, _⟩ := entry_effect s (initial_save s r) (initial_initialize s r)
  have addr (n : Nat) (hn : n < 96) :
      out.mem.cells (savedFrame s + BitVec.ofNat 64 n) = (frameMem s 96#64).cells (savedFrame s + BitVec.ofNat 64 n) := by
    obtain ⟨input, square, product⟩ := saved_local_delta s n hn
    rw [body.outside _ (sp.symm ▸ And.intro square product), mem, storeWords_eq, storeWords_eq]
    exact (writeWords_outside _ _ _ _ _ (sp.symm ▸ product)).trans
      (writeWords_outside _ _ _ _ _ (sp.symm ▸ input))
  refine ⟨(initial_save s r).frameAligned, body.stack.trans sp, ?_, ?_, ?_⟩
  · intro i
    apply caller_read_of_bytes
    intro j hj
    have n : 8 * i.val + j < 96 := by have := i.isLt; omega
    rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    have same := addr (8 * i.val + j) n
    have grant := r.stackRead _ (saved_inside s r _ n)
    have saved := Crypto.HMACSHA256.ARM64.writeWords_canRead s.mem (savedFrame s)
      (fun j => s.readReg64 (savedRegister j)) 12 _ _ grant
    change (frameMem s 96#64).canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val + j)) 1 = true at saved
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm, Arm64.Memory.isLazyFree, same] using saved
  · intro i
    have goal := writeWords_word s.mem (savedFrame s) (fun j => s.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide)
    refine Eq.trans (?_ : out.mem.read64 (atByte (savedFrame s) (8 * i.val)) = (frameMem s 96#64).read64 (atByte (savedFrame s) (8 * i.val))) goal
    apply read64_eq_of_cells
    intro j
    rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact addr _ (by have := i.isLt; have := j.isLt; omega)
  · intro i j
    rw [body.destination, destination]
    apply caller_outside_delta (outputRegionOf s) r.targetValid
    intro contained
    apply r.targetApart _ ⟨?_, contained⟩
    rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact saved_inside s r _ (by have := i.isLt; have := j.isLt; omega)

end Crypto.X25519.Invert.ARM64
