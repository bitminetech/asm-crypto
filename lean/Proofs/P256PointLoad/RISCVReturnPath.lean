import Proofs.P256PointLoad.RISCVRanges

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (execute data_grants_of_events)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private theorem saved_read {base : BitVec 64} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (slot : FrameSlot) (member : slot ∈ frameSlots) :
    (Access.read (s.reg 2 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double).permitted s.mem = true := by
  have sites : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have granted : ∀ p, (stackAt c.cpu).Contains p → s.mem.canRead p 1 = true :=
    fun p inside => engine.geometry.readable p 1 (c.readStack p inside)
  have alignment : (stackAt c.cpu).base.toNat % 16 = 0 :=
    stackRegion_aligned _ _ c.stackAligned (by decide) c.stackAvailable
  have address : s.reg 2 + BitVec.ofNat 64 (128 + 8 * slot.index) =
      (stackAt c.cpu).base + BitVec.ofNat 64 (160 + 8 * slot.index) := by
    rw [engine.stack, BitVec.ofNat_add, BitVec.ofNat_add]
    change _ = c.cpu.reg 2 - 272#64 + (160#64 + _)
    rw [← BitVec.add_assoc, ← BitVec.add_assoc]
    have baseEq : c.cpu.reg 2 - 240#64 + 128#64 = c.cpu.reg 2 - 272#64 + 160#64 := by bv_omega
    rw [baseEq]
  rw [address]
  apply word_read c.stackValid (by omega) granted
  · omega
  · change 160 + 8 * slot.index + 8 ≤ 272
    have := sites slot member
    omega

def leaveTrace (s : CPU) : List (List Access) :=
  Crypto.AES128CTR.RISCV64.observations (leave.map Crypto.AES128CTR.RISCV64.Op.core) s

theorem leave_observed {base : BitVec 64} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (site : s.pc = base + 1012#64) :
    Native c s (leaveTrace s) (execute leave s) ∧ Returned c.cpu s (execute leave s) := by
  have checked : checkFragment frameImage 1012 (leave.map Crypto.AES128CTR.RISCV64.Op.core) = true :=
    by decide +kernel
  have data := data_grants_of_events leave s (fun event member => by
    rw [epilogue_events] at member
    obtain ⟨slot, shape, rfl⟩ := List.mem_map.mp member
    exact saved_read engine slot shape)
  have path := parent_observed engine.geometry site checked data
  refine ⟨path, return_effect _ _ engine.stack c.returnAligned ?_⟩
  intro i
  have offset : s.reg 2 + BitVec.ofNat 64 (128 + i.val) = (savedAt c.cpu).base + BitVec.ofNat 64 i.val := by
    rw [engine.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [offset]
  exact engine.saved _ (caller_region_contains_offset (savedAt c.cpu) (saved_valid c) i.val i.isLt)

theorem leave_native {base : BitVec 64} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (site : s.pc = base + 1012#64) :
    ∃ events, Native c s events (execute leave s) ∧ Returned c.cpu s (execute leave s) :=
  ⟨_, leave_observed engine site⟩

theorem bad_tag_return {base : BitVec 64} (c : Invocation base)
    (tag : c.cpu.mem.read8 (inputAt c.cpu).base ≠ 4#8) :
    ∃ events, Native c c.cpu events (execute leave (tagDispatch c.cpu)) ∧
      Returned c.cpu (tagDispatch c.cpu) (execute leave (tagDispatch c.cpu)) ∧
      (execute leave (tagDispatch c.cpu)).reg 10 = 5#64 := by
  obtain ⟨entry, first, engine, position⟩ := started c
  rw [if_neg tag] at position
  obtain ⟨last, after, returned⟩ := leave_native engine position
  exact ⟨entry ++ last, first.append after, returned, returned.status.trans (tag_dispatch_effect c.cpu (tag_nonalias c)).status⟩

end Crypto.P256.PointLoad.RISCV64
