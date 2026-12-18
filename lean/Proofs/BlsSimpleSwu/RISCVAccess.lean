import Proofs.BlsSimpleSwu.RISCVGeometry
import Proofs.BlsSimpleSwu.RISCVFrameReplay
import Proofs.BlsSimpleSwu.RISCVBranchReplay
import Proofs.BlsSimpleSwu.RISCVScanReplay
import Proofs.BlsSimpleSwu.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Memory Width)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion)

open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)

variable {base : Addr}

theorem wrapper_loaded (c : Invocation base) : CodeLoadedAt base c.cpu := by
  apply (congrArg (fun b => CodeLoadedAt b c.cpu) c.pc).mp
  refine ⟨c.encoded .wrapper, ?_⟩
  intro i bound
  apply Bool.eq_false_iff.mpr
  intro bad
  have inside : (codeArea c.cpu .wrapper).Contains (c.cpu.pc + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (c.validCode .wrapper) _ (by
      change i < byteLength riscvInstructions + 2
      omega)
  exact c.separated _ (c.permissions.write _ bad) (.inr (.inl ⟨.wrapper,inside⟩))

theorem wrapper_grants (c : Resources base) : CodeGrants riscvInstructions base c.cpu := by
  apply (congrArg (fun b => CodeGrants riscvInstructions b c.cpu) c.pc).mp
  refine ⟨c.alignedCode .wrapper, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i h
  exact (allPerm_true_iff _ _ _ _).mp (c.placed .wrapper).executable i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

theorem frame_aligned (c : Resources base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have h : (frame c.cpu).base.toNat % 16 = 0 :=
    stackRegion_aligned _ 2544 c.stackAligned (by decide) c.stackAvailable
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

private theorem slot_index_bound (slot : FrameSlot) (member : slot ∈ frameSlots) :
    slot.index < 13 := by
  have all : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  exact all slot member

theorem stack_slot_addr (s : CPU) (slot : FrameSlot) :
    reservedStack s 880 + savedOffset 880 slot =
      (frame s).base + BitVec.ofNat 64 (2432 + 8 * slot.index) := by
  simp only [reservedStack, savedOffset, frame, stackRegion, BitVec.ofNat_add]
  bv_omega

theorem caller_save_grants (h : Resources base) :
    ∀ slot ∈ frameSlots, (Access.write (reservedStack h.cpu 880 + savedOffset 880 slot) .double).permitted h.cpu.mem = true := by
  intro slot hit
  rw [stack_slot_addr]
  apply write_region h.cpu.mem _ (frame_valid h) h.writeFrame
  · have fits := slot_index_bound slot hit
    change 2432 + 8 * slot.index + 8 ≤ 2544
    omega
  · exact frame_aligned h
  · change (2432 + 8 * slot.index) % 8 = 0
    omega

theorem caller_restore_grants (h : Resources base) :
    ∀ slot ∈ frameSlots, (Access.read (reservedStack h.cpu 880 + savedOffset 880 slot) .double).permitted h.cpu.mem = true := by
  intro slot hit
  rw [stack_slot_addr]
  apply read_region h.cpu.mem _ (frame_valid h) h.readFrame
  · have fits := slot_index_bound slot hit
    change 2432 + 8 * slot.index + 8 ≤ 2544
    omega
  · exact frame_aligned h
  · change (2432 + 8 * slot.index) % 8 = 0
    omega

theorem working_address (s : CPU) (n : Nat) :
    workingStack s + BitVec.ofNat 64 n = (frame s).base + BitVec.ofNat 64 (1552 + n) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 n) (work_base s).symm

theorem work_read (c : Resources base) (n : Nat) (fit : n + 8 ≤ 880) (aligned : n % 8 = 0) :
    (Access.read (workingStack c.cpu + BitVec.ofNat 64 n) .double).permitted c.cpu.mem = true := by
  rw [working_address]
  apply read_region _ _ (frame_valid c) c.readFrame
  · change 1552 + n + 8 ≤ 2544; omega
  · exact frame_aligned c
  · change (1552 + n) % 8 = 0; omega

theorem work_write (c : Resources base) (n : Nat) (fit : n + 8 ≤ 880) (aligned : n % 8 = 0) :
    (Access.write (workingStack c.cpu + BitVec.ofNat 64 n) .double).permitted c.cpu.mem = true := by
  rw [working_address]
  apply write_region _ _ (frame_valid c) c.writeFrame
  · change 1552 + n + 8 ≤ 2544; omega
  · exact frame_aligned c
  · change (1552 + n) % 8 = 0; omega

#print axioms wrapper_loaded
#print axioms wrapper_grants
#print axioms frame_aligned
#print axioms read_region
#print axioms write_region
#print axioms stack_slot_addr
#print axioms caller_save_grants
#print axioms caller_restore_grants
#print axioms working_address
#print axioms work_read
#print axioms work_write

end Crypto.BlsSimpleSwu.RISCV64
