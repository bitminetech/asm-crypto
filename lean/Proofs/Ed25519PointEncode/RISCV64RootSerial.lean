import Proofs.Ed25519PointEncode.RISCV64FieldSeries

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem beforeSaved {base : Addr} (c : Invocation base) (p : Addr)
    (held : (slice (stackRegion c.cpu) 368 112).Contains p) : ¬(bodyRegion c.cpu).Contains p := by
  intro hit
  exact disjointSlices (lo := 0) (lowCount := 368) (hi := 368) (highCount := 112) c.stack.ram.noWrap
    (by change 368 ≤ 480; decide) (by change 480 ≤ 480; decide) (by decide) (by decide) (by decide) p ⟨hit, held⟩

private theorem holdsSaved {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    (slice (stackRegion c.cpu) 368 112).Contains
      (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  let area := slice (stackRegion c.cpu) 368 112
  have address : area.base = savedBase c.cpu := by
    change c.cpu.reg 2#5 - 480#64 + 368#64 = c.cpu.reg 2#5 - 112#64
    bv_omega
  rw [← address, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _
    (Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stack.ram.noWrap (by change 480 ≤ 480; decide) (by decide))
  change 8 * i.val + j.val < 112
  have := i.isLt
  have := j.isLt
  omega

theorem FieldOutcome.rootSaved {base : Addr} {c : Invocation base} {s : CPU} (h : FieldOutcome c s) (i : Fin 13) :
    s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (frameSlot i.val).register := by
  have saved : (powerEntry c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
    rw [memoryAtPower c]
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
  rw [← saved]
  apply read64_eq_of_cells
  intro j
  exact h.kept _ (beforeSaved c _ (holdsSaved c i j))

structure EncoderResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  bytes : fieldAt out (outputRegion c.cpu).base = (reference (pointAt c.cpu)).2

def instructionBound : Nat :=
  Crypto.Ed25519.FePow.RISCV64.instructionBound + 2 * 236 + 2 * 56 + 16 + 21 + 13 + 15

set_option maxHeartbeats 3500000 in
theorem serialEncoder {base : Addr} (c : Invocation base) (a : base.toNat % 8 = 0) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events out ∧ events.length ≤ instructionBound ∧ EncoderResult c out ∧
      ∃ s p x y fx pe xe ye fxe fye, FinishTail c s ∧ ChildEvents c a p x y fx pe xe ye fxe fye ∧
        events = (((observePolyCode encodeEntryCode c.cpu ++ observePolyCode encodePowerCall (saved c.cpu)) ++
          fieldEvents p x y fx pe xe ye fxe fye) ++ observePolyCode encodeFinishCode s) ++
          observePolyCode encodeReturnCode (encodedPointStored s) := by
  obtain ⟨es, entry, entrySize, entryEq⟩ := power_counted c
  obtain ⟨s, fs, fields, fieldSize, result, publicShape⟩ := serialFields c a
  have beforeFinish := entry.append fields
  have finish := result.finish
  have text := c.text.native beforeFinish
  have rights := c.permissions.preserved beforeFinish.permissions
  have stack s' (ran : ByteArea s' (reservedStack c.cpu 96) 208) (ptr : s'.reg 2#5 = c.cpu.reg 2#5 - 208#64) :
      ByteArea s' (s'.reg 2#5) 208 := ptr.symm ▸ ran
  have ram : RAMWindow (s.reg 8#5) 32 := finish.destination.symm ▸ c.outputRAM
  have align := finish.destination.symm ▸ c.outputAligned
  have write : ∀ i < 32, s.mem.canWrite (s.reg 8#5 + BitVec.ofNat 64 i) 1 = true := by
    intro i fit
    rw [finish.destination]
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm beforeFinish.permissions]
    exact c.outputWrite _ (caller_region_contains_offset _ c.outputRAM.noWrap _ fit)
  have preStack := stack s (traceArea beforeFinish (localArea c)) finish.stack
  have grants := finishGrants preStack ram align write
  obtain ⟨gs, packing, packSize, packEq⟩ := finish_counted text c.even finish.pc grants rights
  have tail := finish.returnTail text c.stack.ram.noWrap c.outputRAM.noWrap grants result.rootSaved
  have last := tail.counted (stack _ (traceArea packing (traceArea beforeFinish (localArea c))) tail.stack)
    (rights.preserved packing.permissions)
  obtain ⟨hs, returning, closeSize, closeEq⟩ := last
  have boundary := tail.effect
  have platform (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
      (returned (encodedPointStored s)).reg r = c.cpu.reg r := by
    have a0 : (saved c.cpu).reg r = c.cpu.reg r := by
      unfold saved
      apply execute_keeps_register
      rcases held with rfl | rfl <;> decide +kernel
    have a1 : (powerEntry c.cpu).reg r = (saved c.cpu).reg r := by
      unfold powerEntry
      apply execute_keeps_register
      rcases held with rfl | rfl <;> decide +kernel
    have a2 : (encodedPointStored s).reg r = s.reg r := by
      unfold encodedPointStored
      apply execute_keeps_register
      rcases held with rfl | rfl <;> decide +kernel
    have a3 : (returned (encodedPointStored s)).reg r = (encodedPointStored s).reg r := by
      unfold returned
      apply execute_keeps_register
      rcases held with rfl | rfl <;> decide +kernel
    exact a3.trans (a2.trans ((result.platform r held).trans (a1.trans a0)))
  refine ⟨returned (encodedPointStored s), _, (beforeFinish.append packing).append returning, ?_,
    ⟨boundary.pc, boundary.stack, boundary.status, boundary.saved, platform, ?_⟩, ?_⟩
  · simp only [List.length_append, instructionBound, entrySize, packSize, closeSize]
    omega
  · have value := finishWords s (finish.separation c.stack.ram.noWrap c.outputRAM.noWrap)
    change (Crypto.X25519.Add.RISCV64.memoryWords (returned (encodedPointStored s)) (outputRegion c.cpu).base).bytes = _
    rw [← finish.destination]
    have same : Crypto.X25519.Add.RISCV64.memoryWords (returned (encodedPointStored s)) (s.reg 8#5) =
        Crypto.X25519.Add.RISCV64.memoryWords (encodedPointStored s) (s.reg 8#5) := by
      unfold Crypto.X25519.Add.RISCV64.memoryWords
      rw [boundary.memory]
    rw [same, value, result.bytes]
  · obtain ⟨p, x, y, fx, pe, xe, ye, fxe, fye, pub, shape⟩ := publicShape
    exact ⟨s, p, x, y, fx, pe, xe, ye, fxe, fye, finish, pub, by rw [entryEq, shape, packEq, closeEq]⟩

end Crypto.Ed25519.PointEncode.RISCV64
