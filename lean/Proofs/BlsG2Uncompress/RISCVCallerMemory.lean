import Proofs.BlsG2Uncompress.RISCVFiniteEntry
import Proofs.BlsFpFromBytes.RISCVStandardInvocation

set_option maxRecDepth 20000
namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Memory Width)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion)

def callerStack (s : CPU) : Region := ⟨s.reg 2#5 - 1936#64, 1936⟩
def callerInput (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def callerOutput (s : CPU) : Region := ⟨s.reg 11#5, 288⟩

structure CallerMemory (s : CPU) : Prop where
  room : 1936 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputAlign : (s.reg 10#5).toNat % 8 = 0
  outputAlign : (s.reg 11#5).toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (callerOutput s).Valid
  stackInput : (callerStack s).Disjoint (callerInput s)
  stackOutput : (callerStack s).Disjoint (callerOutput s)
  outputInput : (callerOutput s).Disjoint (callerInput s)
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
def OutputWritable (s : CPU) : Prop :=
  ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true

theorem caller_stack_base {s : CPU} (h : CallerMemory s) :
    (callerStack s).base.toNat = (s.reg 2#5).toNat - 1936 :=
  Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub _ h.room

theorem caller_stack_valid {s : CPU} (h : CallerMemory s) : (callerStack s).Valid := by
  have room := h.room
  unfold Region.Valid
  rw [caller_stack_base h]
  change (s.reg 2#5).toNat - 1936 + 1936 ≤ 2^64
  have b := (s.reg 2#5).isLt
  omega

theorem caller_stack_aligned {s : CPU} (h : CallerMemory s) : (callerStack s).base.toNat % 8 = 0 := by
  rw [caller_stack_base h]
  have a := h.stackAlign
  have r := h.room
  omega

private theorem aligned_at (region : Region) (valid : region.Valid) (width : Width) (off : Nat)
    (inside : off + width.bytes ≤ region.bytes)
    (baseAligned : region.base.toNat % width.bytes = 0) (offsetAligned : off % width.bytes = 0) :
    (region.base + BitVec.ofNat 64 off).toNat % width.bytes = 0 := by
  have baseRange := region.base.isLt
  have endRange := valid
  change region.base.toNat + region.bytes ≤ 2^64 at endRange
  have count : 0 < width.bytes := by cases width <;> decide
  have actual : (region.base + BitVec.ofNat 64 off).toNat = region.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega)]
  rw [actual, Nat.add_mod, baseAligned, offsetAligned]
  simp

theorem read_region (m : Memory) (r : Region) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → m.canRead p 1 = true) (width : Width) (off : Nat)
    (inside : off + width.bytes ≤ r.bytes)
    (apart : r.base.toNat % width.bytes = 0) (aligned : off % width.bytes = 0) :
    (Access.read (r.base + BitVec.ofNat 64 off) width).permitted m = true := by
  simp only [Access.permitted, Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr (aligned_at r valid width off inside apart aligned),
    caller_region_read m r valid grant off width.bytes inside⟩

theorem write_region (m : Memory) (r : Region) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → m.canWrite p 1 = true) (width : Width) (off : Nat)
    (inside : off + width.bytes ≤ r.bytes)
    (apart : r.base.toNat % width.bytes = 0) (aligned : off % width.bytes = 0) :
    (Access.write (r.base + BitVec.ofNat 64 off) width).permitted m = true := by
  simp only [Access.permitted, Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr (aligned_at r valid width off inside apart aligned),
    caller_region_write m r valid grant off width.bytes inside⟩

theorem saved_region_base {s : CPU} (h : CallerMemory s) :
    (captureSavedRegion s).base.toNat = (s.reg 2#5).toNat - 112 :=
  Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := h.room; omega)

theorem saved_region_valid {s : CPU} (h : CallerMemory s) : (captureSavedRegion s).Valid := by
  unfold Region.Valid
  rw [saved_region_base h]
  change (s.reg 2#5).toNat - 112 + 104 ≤ 2^64
  have b := (s.reg 2#5).isLt
  omega

theorem saved_in_caller_stack {s : CPU} (h : CallerMemory s) (p : Addr)
    (hit : (captureSavedRegion s).Contains p) : (callerStack s).Contains p := by
  simp only [Region.Contains, saved_region_base h, caller_stack_base h] at hit ⊢
  change _ ∧ _ < (s.reg 2#5).toNat - 1936 + 1936
  change _ ∧ _ < (s.reg 2#5).toNat - 112 + 104 at hit
  have room := h.room
  omega

private theorem slot_index_bound (slot : FrameSlot) (member : slot ∈ frameSlots) :
    slot.index < 13 := by
  have all : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  exact all slot member

theorem stack_slot_addr (s : CPU) (slot : FrameSlot) :
    reservedStack s 400 + savedOffset 400 slot =
      (callerStack s).base + BitVec.ofNat 64 (1824 + 8 * slot.index) := by
  simp only [reservedStack, savedOffset, callerStack, BitVec.ofNat_add]
  bv_omega

theorem caller_save_grants {s : CPU} (h : CallerMemory s) :
    ∀ slot ∈ frameSlots, (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true := by
  intro slot hit
  rw [stack_slot_addr]
  apply write_region s.mem _ (caller_stack_valid h) h.writeStack
  · have fits := slot_index_bound slot hit
    change 1824 + 8 * slot.index + 8 ≤ 1936
    omega
  · exact caller_stack_aligned h
  · change (1824 + 8 * slot.index) % 8 = 0
    omega

theorem caller_restore_grants {s : CPU} (h : CallerMemory s) :
    ∀ slot ∈ frameSlots, (Access.read (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true := by
  intro slot hit
  rw [stack_slot_addr]
  apply read_region s.mem _ (caller_stack_valid h) h.readStack
  · have fits := slot_index_bound slot hit
    change 1824 + 8 * slot.index + 8 ≤ 1936
    omega
  · exact caller_stack_aligned h
  · change (1824 + 8 * slot.index) % 8 = 0
    omega

theorem caller_entry_access {s : CPU} (h : CallerMemory s) : EntryAccess s := by
  refine ⟨caller_save_grants h, ?_, saved_region_valid h, ?_⟩
  · rw [(capture_effect s).input]
    have readByte : (Access.read (s.reg 10#5) .byte).permitted s.mem = true := by
      unfold Access.permitted
      simp only [Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
      apply h.readInput
      simpa only [callerInput, BitVec.add_zero] using
        caller_region_contains_offset (callerInput s) h.inputValid 0 (by change 0 < 96; decide)
    exact Crypto.AES128CTR.RISCV64.run_permitted_after capture s _ readByte
  · intro i hi hit
    exact h.stackInput _ ⟨saved_in_caller_stack h _ hit,
      caller_region_contains_offset (callerInput s) h.inputValid i hi⟩

theorem finite_entry_stack_base {s : CPU} (h : CallerMemory s) :
    ((finiteEntry s).reg 2#5).toNat = (s.reg 2#5).toNat - 512 := by
  rw [(finite_entry_state s).1]
  exact Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := h.room; omega)

theorem finite_stack_addr (s : CPU) (off : Nat) :
    (finiteEntry s).reg 2#5 + BitVec.ofNat 64 off =
    (callerStack s).base + BitVec.ofNat 64 (1424 + off) := by
  rw [(finite_entry_state s).1]
  simp only [callerStack, BitVec.ofNat_add]
  bv_omega

theorem finite_stack_region {s : CPU} (h : CallerMemory s) (off n : Nat)
    (fits : off + n ≤ 512) :
    let r : Region := ⟨(finiteEntry s).reg 2#5 + BitVec.ofNat 64 off, n⟩
    r.Valid ∧ ∀ p, r.Contains p → (callerStack s).Contains p := by
  have total : (s.reg 2#5).toNat < 2^64 := (s.reg 2#5).isLt
  have room := h.room
  have same : ((finiteEntry s).reg 2#5 + BitVec.ofNat 64 off).toNat = (s.reg 2#5).toNat - 512 + off := by
    rw [BitVec.toNat_add, finite_entry_stack_base h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Region.Valid, same]
    omega
  · intro p hit
    simp only [Region.Contains, same] at hit
    simp only [Region.Contains, caller_stack_base h]
    change _ ∧ _ < (s.reg 2#5).toNat - 1936 + 1936
    omega

theorem finite_entry_carries_grant (s : CPU) (a : Access) (granted : a.permitted s.mem = true) :
    a.permitted (finiteEntry s).mem = true := by
  rw [(finite_entry_state s).2.2.2.2]
  exact Crypto.AES128CTR.RISCV64.run_permitted_after capture s a granted

theorem finite_stack_read {s : CPU} (h : CallerMemory s) (w : Width) (off : Nat)
    (fits : off + w.bytes ≤ 512) (aligned : off % w.bytes = 0) :
    (Access.read ((finiteEntry s).reg 2#5 + BitVec.ofNat 64 off) w).permitted (finiteEntry s).mem = true := by
  apply finite_entry_carries_grant
  rw [finite_stack_addr]
  apply read_region s.mem _ (caller_stack_valid h) h.readStack
  · change 1424 + off + w.bytes ≤ 1936
    omega
  · have base := caller_stack_aligned h
    cases w <;> simp only [Width.bytes] <;> omega
  · cases w <;> simp only [Width.bytes] at aligned ⊢ <;> omega

theorem finite_stack_write {s : CPU} (h : CallerMemory s) (w : Width) (off : Nat)
    (fits : off + w.bytes ≤ 512) (aligned : off % w.bytes = 0) :
    (Access.write ((finiteEntry s).reg 2#5 + BitVec.ofNat 64 off) w).permitted (finiteEntry s).mem = true := by
  apply finite_entry_carries_grant
  rw [finite_stack_addr]
  apply write_region s.mem _ (caller_stack_valid h) h.writeStack
  · change 1424 + off + w.bytes ≤ 1936
    omega
  · have base := caller_stack_aligned h
    cases w <;> simp only [Width.bytes] <;> omega
  · cases w <;> simp only [Width.bytes] at aligned ⊢ <;> omega

theorem caller_finite_copy {s : CPU} (h : CallerMemory s) : FiniteCopyAccess (finiteEntry s) := by
  have src := (finite_entry_state s).2.1
  have dst := finite_stack_region h 288 96 (by decide)
  refine ⟨?_, dst.1, ?_, ?_, ?_, finite_stack_read h .byte 288 (by decide) (by decide),
    finite_stack_write h .byte 288 (by decide) (by decide)⟩
  · rw [src]
    exact h.inputValid
  · rw [src]
    intro p hit
    exact h.stackInput p ⟨dst.2 p hit.1, hit.2⟩
  · intro n hn
    rw [src]
    apply finite_entry_carries_grant
    apply read_region s.mem _ h.inputValid h.readInput
    · change 8 * n + 8 ≤ 96
      omega
    · exact h.inputAlign
    · change (8 * n) % 8 = 0; omega
  · intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact finite_stack_write h .double (288 + 8 * n) (by change 288 + 8*n + 8 ≤ 512; omega)
      (by change (288 + 8*n) % 8 = 0; omega)

#print axioms caller_stack_base
#print axioms caller_stack_valid
#print axioms caller_stack_aligned
#print axioms read_region
#print axioms write_region
#print axioms saved_region_base
#print axioms saved_region_valid
#print axioms saved_in_caller_stack
#print axioms stack_slot_addr
#print axioms caller_save_grants
#print axioms caller_restore_grants
#print axioms caller_entry_access
#print axioms finite_entry_stack_base
#print axioms finite_stack_addr
#print axioms finite_stack_region
#print axioms finite_entry_carries_grant
#print axioms finite_stack_read
#print axioms finite_stack_write
#print axioms caller_finite_copy

end Crypto.BlsG2Uncompress.RISCV64
