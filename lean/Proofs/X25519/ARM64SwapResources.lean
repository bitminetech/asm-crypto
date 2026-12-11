import Proofs.X25519.ARM64SwapCall
import Proofs.X25519.ARM64WorkChain
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.X25519Cswap (fieldRegion FieldRegions)
open Crypto.X25519Cswap.ARM64 (FieldAccess PairAccess PairResult pairMemory pairAddress swapPair)
open Crypto.Baseline (Region)

private theorem slot_fit (slot : Slot) : slot.offset + 32 ≤ 512 := by
  cases slot <;> decide +kernel

def slotRegion (sp : BitVec 64) (slot : Slot) : Region :=
  fieldRegion (sp + BitVec.ofNat 64 slot.offset)

theorem slot_valid {sp : BitVec 64} (slot : Slot) (stack : (⟨sp, 512⟩ : Region).Valid) :
    (slotRegion sp slot).Valid :=
  regionSlice_valid _ _ _ stack (slot_fit slot)

theorem different_slots {sp : BitVec 64} {left right : Slot}
    (apart : left ≠ right) : (slotRegion sp left).Disjoint (slotRegion sp right) := by
  intro p hit
  obtain ⟨i, address⟩ := disclosure_region_offset _ _ hit.1
  have li : i.val < 32 := i.isLt
  have point : p = sp + BitVec.ofNat 64 (left.offset + i.val) := by
    rw [address]
    change sp + BitVec.ofNat 64 left.offset + BitVec.ofNat 64 i.val = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [point] at hit
  exact absent_from_slot apart li hit.2

theorem slot_byte {s : Arm64.State} (slots : StackSlots s) {slot : Slot} {p : BitVec 64}
    (hit : (slotRegion s.sp slot).Contains p) :
    s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  obtain ⟨i, address⟩ := disclosure_region_offset _ _ hit
  have within : i.val < 32 := i.isLt
  let index : Fin 4 := ⟨i.val / 8, by omega⟩
  let base := s.sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 (index.val * 8)
  have whereAt : p = base + BitVec.ofNat 64 (i.val % 8) := by
    have addressOffset : i.val = index.val * 8 + i.val % 8 := by dsimp [index]; omega
    rw [address]
    change s.sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 i.val = _
    conv_lhs => rw [addressOffset]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have inside : Crypto.RISCV64.InRegion base 8 p .byte := by
    refine ⟨i.val % 8, ?_, ?_, whereAt⟩ <;>
      simp [Crypto.RISCV64.Width.bytes] <;> omega
  exact ⟨inside.readable (slots.reads slot index), inside.writable (slots.writes slot index)⟩

theorem swap_access {s called : Arm64.State} {left right : Slot}
    (slots : StackSlots s) (stack : (⟨s.sp, 512⟩ : Region).Valid) (apart : left ≠ right)
    (memory : called.mem = s.mem)
    (args : (CallPlan.swap left right).arguments s called) : FieldAccess called := by
  obtain ⟨⟨arg0, arg1⟩, _⟩ := args
  have l : fieldRegion (called.readReg64 .x0) = slotRegion s.sp left := congrArg fieldRegion arg0
  have r : fieldRegion (called.readReg64 .x1) = slotRegion s.sp right := congrArg fieldRegion arg1
  refine ⟨⟨by rw [l]; exact slot_valid _ stack, by rw [r]; exact slot_valid _ stack,
    by rw [l, r]; exact different_slots apart⟩, ?_, ?_, ?_, ?_⟩
  · intro p hit
    rw [l] at hit
    rw [memory]
    exact (slot_byte slots hit).1
  · intro p hit
    rw [r] at hit
    rw [memory]
    exact (slot_byte slots hit).1
  · intro p hit
    rw [l] at hit
    rw [memory]
    exact (slot_byte slots hit).2
  · intro p hit
    rw [r] at hit
    rw [memory]
    exact (slot_byte slots hit).2

private theorem pair_access (s : Arm64.State) (access : FieldAccess s) (start : Nat)
    (fit : start + 2 ≤ 4) : PairAccess s (BitVec.ofNat 64 (8 * start)) := by
  have fits (i : Fin 2) : 8 * start + 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  constructor <;> intro i
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_read s.mem _ access.layout.leftValid access.leftRead _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_read s.mem _ access.layout.rightValid access.rightRead _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_write s.mem _ access.layout.leftValid access.leftWrite _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_write s.mem _ access.layout.rightValid access.rightWrite _ 8 (fits i)

private theorem pair_keeps_reads {s out : Arm64.State} {off : BitVec 64} {swap : Bool}
    (effect : PairResult s off swap out) (p : BitVec 64) (n : Nat)
    (was : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  rw [effect.memory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ was)

private theorem pair_keeps_writes {s out : Arm64.State} {off : BitVec 64} {swap : Bool}
    (effect : PairResult s off swap out) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  simp only [effect.memory, pairMemory, writeWords_canWrite]

private theorem pair_keeps_access {s out : Arm64.State} {off : BitVec 64} {swap : Bool}
    (effect : PairResult s off swap out) (access : FieldAccess s) : FieldAccess out := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [effect.left, effect.right]
    exact access.layout
  · intro p hit
    rw [effect.left] at hit
    exact pair_keeps_reads effect p 1 (access.leftRead p hit)
  · intro p hit
    rw [effect.right] at hit
    exact pair_keeps_reads effect p 1 (access.rightRead p hit)
  · intro p hit
    rw [effect.left] at hit
    exact (pair_keeps_writes effect p 1).trans (access.leftWrite p hit)
  · intro p hit
    rw [effect.right] at hit
    exact (pair_keeps_writes effect p 1).trans (access.rightWrite p hit)

attribute [local irreducible] runDecoded

theorem swap_body_keeps_grants (s : Arm64.State) (swap : Bool) (access : FieldAccess s)
    (mask : s.readReg64 .x2 = Crypto.X25519Cswap.maskWord swap) :
    let out := Crypto.X25519Cswap.ARM64.execute s
    (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      (∀ p n, out.mem.canWrite p n = s.mem.canWrite p n) := by
  let first := runDecoded (swapPair 0) s
  let second := runDecoded (swapPair 16) first
  have start : PairResult s 0 swap first :=
    Crypto.X25519Cswap.ARM64.swapPair_effect s 0 swap (pair_access s access 0 (by decide)) mask
  have finish : PairResult first 16 swap second :=
    Crypto.X25519Cswap.ARM64.swapPair_effect first 16 swap
      (pair_access first (pair_keeps_access start access) 2 (by decide)) (start.mask.trans mask)
  have ret (t : Arm64.State) : (runDecoded Crypto.X25519Cswap.ARM64.returnCode t).mem = t.mem := by
    simp only [Crypto.X25519Cswap.ARM64.returnCode, runDecoded]
    rfl
  have done : (Crypto.X25519Cswap.ARM64.execute s).mem = second.mem := by
    unfold Crypto.X25519Cswap.ARM64.execute Crypto.X25519Cswap.ARM64.code
    rw [run_append, run_append, ret]
  simp only [done]
  exact ⟨fun p n was => pair_keeps_reads finish p n (pair_keeps_reads start p n was),
    fun p n => (pair_keeps_writes finish p n).trans (pair_keeps_writes start p n)⟩

end Crypto.X25519.Ladder.ARM64
