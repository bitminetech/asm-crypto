import Proofs.P256PointLoad.RISCVCoordinateGrants
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64 (data_grants_of_events aligned_add)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots enteredFrame)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta caller_region_contains_offset)

set_option maxRecDepth 18500
set_option maxHeartbeats 9000000

def savedAt (s : CPU) : Region := ⟨s.reg 2 - 240#64 + 128#64, 104⟩

structure Engine {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  geometry : SegmentState c s
  input : s.reg 18 = (inputAt c.cpu).base
  output : s.reg 9 = (outputAt c.cpu).base
  pool : s.reg 27 = (tableAt base).base
  stack : s.reg 2 = c.cpu.reg 2 - 240#64
  saved : ∀ p, (savedAt c.cpu).Contains p → s.mem.cells p = (enteredFrame .finish c.cpu).mem.cells p

theorem Invocation.stackValid {base : Addr} (c : Invocation base) : (stackAt c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

private theorem saved_slice (s : CPU) : savedAt s = regionSlice (stackAt s) 160 104 := by
  have address : s.reg 2 - 240#64 + 128#64 = s.reg 2 - 272#64 + 160#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 104) address

theorem saved_valid {base : Addr} (c : Invocation base) : (savedAt c.cpu).Valid := by
  rw [saved_slice]
  exact regionSlice_valid _ _ _ c.stackValid (by change 160 + 104 ≤ 272; decide)

theorem tag_nonalias {base : Addr} (c : Invocation base) :
    104 ≤ (c.cpu.reg 10 - (c.cpu.reg 2 - 240#64 + 128#64)).toNat := by
  change 104 ≤ ((inputAt c.cpu).base - (savedAt c.cpu).base).toNat
  apply caller_outside_delta _ (saved_valid c)
  intro hit
  have stack : (stackAt c.cpu).Contains (inputAt c.cpu).base := by
    rw [saved_slice] at hit
    exact regionSlice_inside _ _ _ c.stackValid (by change 160 + 104 ≤ 272; decide) _ hit
  apply c.separated _ (.inr stack)
  exact .inr (.inr (by simpa using caller_region_contains_offset (inputAt c.cpu) c.inputValid 0 (by change 0 < 65; decide)))

private theorem frame_write {base : Addr} (c : Invocation base) (slot : FrameSlot) (member : slot ∈ frameSlots) :
    (Access.write (c.cpu.reg 2 - 240#64 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double).permitted c.cpu.mem = true := by
  have slots : ∀ p ∈ frameSlots, p.index < 13 := by decide +kernel
  have address : c.cpu.reg 2 - 240#64 + BitVec.ofNat 64 (128 + 8 * slot.index) =
      (stackAt c.cpu).base + BitVec.ofNat 64 (160 + 8 * slot.index) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    change _ = c.cpu.reg 2 - 272#64 + (160#64 + _)
    rw [← BitVec.add_assoc, ← BitVec.add_assoc]
    have baseEq : c.cpu.reg 2 - 240#64 + 128#64 = c.cpu.reg 2 - 272#64 + 160#64 := by bv_omega
    rw [baseEq]
  rw [address]
  have stackAlign : (stackAt c.cpu).base.toNat % 16 = 0 :=
    stackRegion_aligned _ _ c.stackAligned (by decide) c.stackAvailable
  have offAlign : (BitVec.ofNat 64 (160 + 8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  have aligned := aligned_add (stackAt c.cpu).base (BitVec.ofNat 64 (160 + 8 * slot.index)) (by omega) offAlign
  have grant := caller_region_write _ _ c.stackValid c.writeStack (160 + 8 * slot.index) 8 (by
    change 160 + 8 * slot.index + 8 ≤ 272
    have := slots slot member
    omega)
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned, grant⟩

private theorem key_read {base : Addr} (c : Invocation base) :
    (Access.read (c.cpu.reg 10) .byte).permitted c.cpu.mem = true := by
  have read := caller_region_read _ _ c.inputValid c.readInput 0 1 (by change 1 ≤ 65; decide)
  simpa [inputAt, Access.permitted, Width.bytes, Nat.mod_one] using read

def startTrace (s : CPU) : List (List Access) :=
  Crypto.AES128CTR.RISCV64.observations ((enter ++ setup ++ testTag).map Crypto.AES128CTR.RISCV64.Op.core) s

private theorem entry_observed {base : Addr} (c : Invocation base) :
    Native c c.cpu (startTrace c.cpu) (tagDispatch c.cpu) := by
  have initial : SegmentState c c.cpu := SegmentState.initial c
  have checked : checkFragment frameImage 0 ((enter ++ setup ++ testTag).map Crypto.AES128CTR.RISCV64.Op.core) = true :=
    by decide +kernel
  apply parent_observed initial (by simpa using c.entry) checked
  apply data_grants_of_events
  rw [prologue_events]
  intro event present
  rcases List.mem_append.mp present with stack | key
  · obtain ⟨slot, member, rfl⟩ := List.mem_map.mp stack
    exact frame_write c slot member
  · exact (List.mem_singleton.mp key).symm ▸ key_read c

theorem started_observed {base : Addr} (c : Invocation base) :
    Native c c.cpu (startTrace c.cpu) (tagDispatch c.cpu) ∧ Engine c (tagDispatch c.cpu) ∧
      (tagDispatch c.cpu).pc = base + (if c.cpu.mem.read8 (inputAt c.cpu).base = 4#8 then 52#64 else 1012#64) := by
  have path := entry_observed c
  have effect := tag_dispatch_effect c.cpu (tag_nonalias c)
  have maps := path.keeps_geometry (SegmentState.initial c)
  refine ⟨path, ⟨maps, effect.input, effect.output, ?_, effect.stack, ?_⟩, ?_⟩
  · rw [effect.pool, c.entry]
    rfl
  · intro p _
    rw [effect.memory]
  · rw [effect.pc, c.entry]
    rfl

theorem started {base : Addr} (c : Invocation base) :
    ∃ events, Native c c.cpu events (tagDispatch c.cpu) ∧ Engine c (tagDispatch c.cpu) ∧
      (tagDispatch c.cpu).pc = base + (if c.cpu.mem.read8 (inputAt c.cpu).base = 4#8 then 52#64 else 1012#64) :=
  ⟨_, started_observed c⟩

end Crypto.P256.PointLoad.RISCV64
