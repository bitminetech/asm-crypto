import Proofs.HKDFSHA256.RISCV64ExpandPreflight

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.HMACSHA256.RISCV64 (HmacRoutine RoutineGrant routineAddress ProgramExecution restoredFrame
  enteredFrame enteredFrame_sp epilogue_restores restoredFrame_memory returned_other_register returnCode
  runOpsEvents frameSlot return_events epilogueEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

def expandScratchWritten (b : ExpandBuffers) (info : ByteList) : Region :=
  regionSlice b.scratch 8 (121 + info.bytes.size)

def expandOutputWritten (b : ExpandBuffers) (length : Nat) : Region :=
  regionSlice b.output 8 (16 + length)

open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

structure ExpandResult (b : ExpandBuffers) (s out : CPU) (prk info : ByteList) (length : Nat)
    (protectedCells : Addr → Prop) : Prop where
  status : out.reg 10 = BitVec.ofNat 64 (expandStatus b prk info length)
  sp : out.reg 2 = s.reg 2
  pc : out.pc = s.reg 1
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  failure : expandStatus b prk info length ≠ 0 →
    ∀ p, protectedCells p → ¬ (savedFrame s).Contains p → out.mem.cells p = s.mem.cells p
  success : expandStatus b prk info length = 0 →
    EncodedByteList out.mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩
  scratchSize : expandStatus b prk info length = 0 →
    out.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  scratchInfo : expandStatus b prk info length = 0 →
    ∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
      info.bytes[i.val]!.toBitVec
  scratchInner : expandStatus b prk info length = 0 →
    ∀ prev, hkdfBlockCount length = prev + 1 →
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  frame : ∀ p, protectedCells p → ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → out.mem.cells p = s.mem.cells p
  platform : PreservesPointers s out
  zeroFrame : length = 0 → expandStatus b prk info length = 0 →
    ∀ p, protectedCells p → ¬ b.stack.Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 8 8).Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 128 info.bytes.size).Contains p →
      ¬ (expandOutputWritten b length).Contains p → out.mem.cells p = s.mem.cells p

theorem ExpandCall.saved_inside {base s b prk info length} (c : ExpandCall base s b prk info length)
    (p : Addr) (within : (savedFrame s).Contains p) : b.stack.Contains p := by
  have saved : savedFrame s = regionSlice b.stack 816 104 := (c.local_region 96 104).symm
  have bytes : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  exact Crypto.HMACSHA256.regionSlice_inside _ _ _ c.valid.stack (by omega) p (saved ▸ within)

theorem ExpandCall.return_from {base s b prk info length} (c : ExpandCall base s b prk info length)
    {t : CPU} {events} (through : ProgramExecution base s events t)
    (pc : t.pc = routineAddress base expand + 0x1cc#64) (sp : t.reg 2#5 = localStack s)
    (preserved : ∀ p, (savedFrame s).Contains p → t.mem.cells p = (enteredFrame .hkdfExpand s).mem.cells p) :
    let out := restoredFrame .hkdfExpand t
    ProgramExecution base t (runOpsEvents (returnCode .hkdfExpand) t) out ∧
      out.reg 2 = s.reg 2 ∧ out.pc = s.reg 1 ∧ out.mem = t.mem ∧ out.reg 10 = t.reg 10 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) := by
  have rd := (through.permissions _ _).2 (c.local_grants 0 208 (by decide)).1
  have settled : t.reg 2#5 = (enteredFrame .hkdfExpand s).reg 2#5 := sp.trans (enteredFrame_sp .hkdfExpand s).symm
  obtain ⟨stack, link, saved⟩ := epilogue_restores .hkdfExpand s t settled c.linkAligned (by
    intro i
    change t.mem.cells (t.reg 2#5 + BitVec.ofNat 64 (96 + i.val)) = _
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    have cells := preserved _ (caller_region_contains_offset _ c.saved_valid _ i.isLt)
    simpa only [savedFrame, HmacRoutine.savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc] using cells)
  have unaffected : (restoredFrame .hkdfExpand t).reg 10 = t.reg 10 := by
    exact returned_other_register .hkdfExpand t 10#5 (by decide) (by decide +kernel)
  exact ⟨expand_epilogue_fetched base t pc (c.code.preserved through) (sp.symm ▸ c.local_alignment)
    (by rw [sp]; simpa only [BitVec.add_zero] using rd), stack, link, restoredFrame_memory _ _, unaffected, saved⟩

theorem ExpandCall.failure_with_events {base s b prk info length} (c : ExpandCall base s b prk info length)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ 50 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events = preflightEvents base b s info length ++
        epilogueEvents .hkdfExpand (routineAddress base expand + 0x1cc#64) (localStack s) := by
  obtain ⟨checked, events, prefixRun, bound, result, shape⟩ := c.preflight_with_events
  obtain ⟨status, eq⟩ := Nat.exists_eq_succ_of_ne_zero failure
  have path := result.next
  rw [eq] at path
  obtain ⟨back, sp, pc, mem, value, saved⟩ :=
    c.return_from prefixRun path.1 result.sp (fun p _ => congrArg (·.cells p) result.memory)
  refine ⟨_, _, prefixRun.append back, ?_, ⟨value.trans (path.2.trans (congrArg (BitVec.ofNat 64) eq.symm)),
    sp, pc, saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have count : (runOpsEvents (returnCode .hkdfExpand) checked).length = 15 := rfl
    rw [List.length_append, count]
    omega
  · intro _ p _ outside
    rw [mem, result.memory]
    exact c.spill_frame p outside
  · intro success
    exact (failure success).elim
  · exact fun success => (failure success).elim
  · exact fun success => (failure success).elim
  · exact fun success => (failure success).elim
  · intro p _ offStack _ _
    rw [mem, result.memory]
    exact c.spill_frame p (fun h => offStack (c.saved_inside p h))
  · apply result.platform.trans
    intro r hr
    rcases hr with rfl | rfl <;>
      exact returned_other_register .hkdfExpand checked _ (by decide) (by decide +kernel)
  · intro _ success
    exact (failure success).elim
  · rw [shape, return_events, path.1, show checked.reg 2#5 = localStack s from result.sp]

theorem ExpandCall.failure_execution {base s b prk info length} (c : ExpandCall base s b prk info length)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ 50 ∧
      ExpandResult b s out prk info length (fun _ => True) := by
  obtain ⟨out, events, run, bound, result, _⟩ := c.failure_with_events failure
  exact ⟨out, events, run, bound, result⟩

end Crypto.HKDFSHA256.RISCV64
