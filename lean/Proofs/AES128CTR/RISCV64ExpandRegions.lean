import Proofs.AES128CTR.RISCV64ExpandReplay
import Proofs.AES128CTR.RISCV64LiteralImage
import Proofs.AES128CTR.RISCV64EncryptRegions

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Width Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (savedOffset reservedStack)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem region_access_aligned (r : Region) (off : Nat) (width : Width)
    (base : r.base.toNat % width.bytes = 0) (offset : off % width.bytes = 0) :
    (r.base + BitVec.ofNat 64 off).toNat % width.bytes = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  cases width <;> simp only [Width.bytes] at * <;> omega

theorem region_access_read (s : CPU) (r : Region) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → s.mem.canRead p 1 = true) (off : Nat) (w : Width)
    (inside : off + w.bytes ≤ r.bytes) (base : r.base.toNat % w.bytes = 0) (offset : off % w.bytes = 0) :
    (Access.read (r.base + BitVec.ofNat 64 off) w).permitted s.mem = true := by
  have read := caller_region_read s.mem _ valid grant off w.bytes inside
  simpa only [Access.permitted, region_access_aligned r off w base offset, beq_self_eq_true, Bool.true_and] using read

theorem region_access_write (s : CPU) (r : Region) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → s.mem.canWrite p 1 = true) (off : Nat) (w : Width)
    (inside : off + w.bytes ≤ r.bytes) (base : r.base.toNat % w.bytes = 0) (offset : off % w.bytes = 0) :
    (Access.write (r.base + BitVec.ofNat 64 off) w).permitted s.mem = true := by
  have write := caller_region_write s.mem _ valid grant off w.bytes inside
  simpa only [Access.permitted, region_access_aligned r off w base offset, beq_self_eq_true, Bool.true_and] using write

def expandStackRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 672
def expandInputRegion (s : CPU) : Region := ⟨s.reg 10#5, 16⟩
def expandScheduleRegion (s : CPU) : Region := ⟨s.reg 11#5, 704⟩

structure ExpandRegions (base : BitVec 64) (s : CPU) : Prop where
  available : 672 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  stackRead : ∀ p, (expandStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (expandStackRegion s).Contains p → s.mem.canWrite p 1 = true
  inputValid : (expandInputRegion s).Valid
  inputAligned : (s.reg 10#5).toNat % 8 = 0
  inputRead : ∀ p, (expandInputRegion s).Contains p → s.mem.canRead p 1 = true
  scheduleValid : (expandScheduleRegion s).Valid
  scheduleAligned : (s.reg 11#5).toNat % 8 = 0
  scheduleRead : ∀ p, (expandScheduleRegion s).Contains p → s.mem.canRead p 1 = true
  scheduleWrite : ∀ p, (expandScheduleRegion s).Contains p → s.mem.canWrite p 1 = true
  constValid : (constantRegion base).Valid
  constAligned : (constantRegion base).base.toNat % 8 = 2
  constRead : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true

private theorem floor (s : CPU) : (expandStackRegion s).base = expandStack s - 320#64 := by
  change s.reg 2#5 - 672#64 = s.reg 2#5 - 352#64 - 320#64
  rw [BitVec.sub_sub]
  rfl

private theorem slot_address (s : CPU) (slot : FrameSlot) :
    expandStack s + savedOffset 240 slot =
      (expandStackRegion s).base + BitVec.ofNat 64 (560 + 8 * slot.index) := by
  simp only [floor, savedOffset, show 560 + 8 * slot.index = 320 + (240 + 8 * slot.index) by omega,
    BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem slot_bound (slot : FrameSlot) (hit : slot ∈ frameSlots) :
    560 + 8 * slot.index + 8 ≤ (672 : Nat) := by
  have checked : frameSlots.all (fun i => decide (i.index < 13)) = true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp checked slot hit)
  omega

theorem expand_permissions_of_regions (base : BitVec 64) (s : CPU) (r : ExpandRegions base s) : ExpandPermissions base s := by
  have stackValid : (expandStackRegion s).Valid := stackRegion_valid _ _ r.available
  have aligned := stackRegion_aligned (s.reg 2#5) 672 r.aligned (by decide) r.available
  have stackAligned (w : Width) : (expandStackRegion s).base.toNat % w.bytes = 0 := by
    change (expandStackRegion s).base.toNat % 16 = 0 at aligned
    cases w <;> simp only [Width.bytes] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro slot inside
    rw [slot_address]
    exact region_access_read s _ stackValid r.stackRead _ .double (slot_bound slot inside) (stackAligned _) (by simp [Width.bytes])
  · intro slot inside
    rw [slot_address]
    exact region_access_write s _ stackValid r.stackWrite _ .double (slot_bound slot inside) (stackAligned _) (by simp [Width.bytes])
  · intro i
    exact word_region_read s (expandInputRegion s) r.inputValid r.inputRead _
      (by change 8 * i.val + 8 ≤ 16; have := i.isLt; omega) r.inputAligned (by omega)
  · intro off w inside offset
    rw [← floor]
    exact region_access_read s _ stackValid r.stackRead off w (by change _ ≤ 672; omega) (stackAligned _) offset
  · intro off w inside offset
    rw [← floor]
    exact region_access_write s _ stackValid r.stackWrite off w (by change _ ≤ 672; omega) (stackAligned _) offset
  · intro i j
    unfold mixLaneAddress expandOutputSlot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_region_read s (expandScheduleRegion s) r.scheduleValid r.scheduleRead _
      (by change 64 * i.val + 8 * j.val + 8 ≤ 704; have := i.isLt; have := j.isLt; omega) r.scheduleAligned (by omega)
  · intro i j
    unfold mixLaneAddress expandOutputSlot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_region_write s (expandScheduleRegion s) r.scheduleValid r.scheduleWrite _
      (by change 64 * i.val + 8 * j.val + 8 ≤ 704; have := i.isLt; have := j.isLt; omega) r.scheduleAligned (by omega)
  · intro i
    exact region_access_read s (constantRegion base) r.constValid r.constRead _ .byte (lt_trans i.isLt (by change 10 < 30; decide)) (by simp [Width.bytes, Nat.mod_one]) (by simp [Width.bytes, Nat.mod_one])

  · exact bitslice_direction_permitted base s r.constValid r.constAligned r.constRead

end Crypto.AES128CTR.RISCV64
