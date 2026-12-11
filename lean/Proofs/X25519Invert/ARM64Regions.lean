import Proofs.X25519Invert.ARM64LoopFrame
import Proofs.AES128CTR.ARM64EncryptRegions

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (alignment_mask savedFrame)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_canRead writeWords_canWrite)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def stackRegionOf (s : Arm64.State) : Region := stackRegion s.sp 224
def inputRegionOf (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def outputRegionOf (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩

structure EntryRegions (s : Arm64.State) : Prop where
  available : 224 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  sourceValid : (inputRegionOf s).Valid
  targetValid : (outputRegionOf s).Valid
  sourceApart : (stackRegionOf s).Disjoint (inputRegionOf s)
  targetApart : (stackRegionOf s).Disjoint (outputRegionOf s)
  stackRead : ∀ p, (stackRegionOf s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegionOf s).Contains p → s.mem.canWrite p 1 = true
  sourceRead : ∀ p, (inputRegionOf s).Contains p → s.mem.canRead p 1 = true
  targetWrite : ∀ p, (outputRegionOf s).Contains p → s.mem.canWrite p 1 = true

private theorem slot (s : Arm64.State) (n : Nat) (fits : n ≤ 224) :
    (stackRegionOf s).base + BitVec.ofNat 64 n = s.sp - BitVec.ofNat 64 (224 - n) := by
  have same := congrArg Region.base (stackRegion_slice s.sp 224 n 0 (by omega))
  exact same

private theorem saved_slot (s : Arm64.State) :
    (stackRegionOf s).base + 128#64 = savedFrame s := slot s 128 (by decide)

private theorem local_slot (s : Arm64.State) :
    (stackRegionOf s).base + 64#64 = savedFrame s - 64#64 := by
  rw [slot s 64 (by decide)]
  unfold savedFrame
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem initial_save (s : Arm64.State) (r : EntryRegions s) : SaveAccess s := by
  have room : 96 ≤ s.sp.toNat := by have := r.available; omega
  refine ⟨beq_iff_eq.mpr (alignment_mask r.aligned),
    alignment_mask (stackRegion_aligned _ _ r.aligned (by decide) room), ?_⟩
  intro i
  have valid := stackRegion_valid s.sp 224 r.available
  have h := caller_region_write s.mem (stackRegionOf s) valid r.stackWrite (128 + 8 * i.val) 8 (by
    change _ ≤ 224; have := i.isLt; omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, saved_slot s] at h

theorem initial_initialize (s : Arm64.State) (r : EntryRegions s) : InitializeAccess (reserved s) := by
  obtain ⟨mem, stack, _, _, _, _⟩ := reserved_effect s (initial_save s r)
  have valid := stackRegion_valid s.sp 224 r.available
  have room : 160 ≤ s.sp.toNat := by have := r.available; omega
  have write (n : Nat) (fits : n + 8 ≤ 160) :
      (reserved s).mem.canWrite ((reserved s).sp + BitVec.ofNat 64 n) 8 = true := by
    rw [stack, ← local_slot s, mem, frameMem, writeWords_canWrite]
    have h := caller_region_write s.mem (stackRegionOf s) valid r.stackWrite (64 + n) 8 (by
      change _ ≤ 224; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine ⟨?_, write 32 (by decide), write 40 (by decide), write 48 (by decide), write 56 (by decide)⟩
  unfold Arm64.State.spAligned
  rw [stack, ← local_slot s, slot s 64 (by decide)]
  exact beq_iff_eq.mpr (alignment_mask (stackRegion_aligned _ _ r.aligned (by decide) room))


theorem entry_permissions (s : Arm64.State) (r : EntryRegions s) (p : BitVec 64) (n : Nat) :
    let out := runDecoded entry s
    (s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      out.mem.canWrite p n = s.mem.canWrite p n := by
  have effect := (entry_effect s (initial_save s r) (initial_initialize s r)).2.1
  dsimp only
  rw [effect]
  simp only [storeWords, frameMem, canWrite_write64, writeWords_canWrite, and_true]
  intro read
  repeat apply canRead_write64
  exact writeWords_canRead _ _ _ _ _ _ read

theorem entry_grants (s : Arm64.State) (r : EntryRegions s) : StackGrants (runDecoded entry s) := by
  let out := runDecoded entry s
  have sp := (entry_effect s (initial_save s r) (initial_initialize s r)).1
  have localSP : out.sp = (stackRegionOf s).base + 64#64 := sp.trans (local_slot s).symm
  have scratch : out.sp - 64#64 = (stackRegionOf s).base := by
    rw [localSP, BitVec.add_sub_cancel]
  have accum : out.sp + 32#64 = (stackRegionOf s).base + 96#64 := by
    rw [localSP, BitVec.add_assoc]
    rfl
  have room : 160 ≤ s.sp.toNat := by have := r.available; omega
  have valid := stackRegion_valid s.sp 224 r.available
  have read (n : Nat) (fits : n + 8 ≤ 224) : out.mem.canRead ((stackRegionOf s).base + BitVec.ofNat 64 n) 8 = true :=
    (entry_permissions s r _ _).1 (caller_region_read s.mem _ valid r.stackRead n 8 fits)
  have write (n : Nat) (fits : n + 8 ≤ 224) : out.mem.canWrite ((stackRegionOf s).base + BitVec.ofNat 64 n) 8 = true :=
    (entry_permissions s r _ _).2.trans (caller_region_write s.mem _ valid r.stackWrite n 8 fits)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (out.sp &&& 15#64 == 0#64) = true
    rw [localSP, slot s 64 (by decide)]
    exact beq_iff_eq.mpr (alignment_mask (stackRegion_aligned _ _ r.aligned (by decide) room))
  · intro i
    have src := (entry_effect s (initial_save s r) (initial_initialize s r)).2.2.2.2.2.2
    rw [show out.readReg64 .x21 = s.readReg64 .x0 from src]
    apply (entry_permissions s r _ _).1
    exact caller_region_read s.mem _ r.sourceValid r.sourceRead _ _ (by change _ ≤ 32; have := i.isLt; omega)
  · intro i
    have h := write (64 + i.val * 8) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    change out.mem.canWrite (out.sp + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rwa [localSP]
  · intro i
    have h := read (64 + i.val * 8) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    change out.mem.canRead (out.sp + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rwa [localSP]
  · intro i
    have h := read (96 + i.val * 8) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    change out.mem.canRead (out.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rwa [accum]
  · intro i
    have h := write (96 + i.val * 8) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    change out.mem.canWrite (out.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rwa [accum]
  · intro i
    change out.mem.canRead (out.sp - 64#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [scratch]
    exact read _ (by have := i.isLt; omega)
  · intro i
    change out.mem.canWrite (out.sp - 64#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [scratch]
    exact write _ (by have := i.isLt; omega)

end Crypto.X25519.Invert.ARM64
