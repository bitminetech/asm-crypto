import Proofs.HKDFSHA256.X86ExpandPreflight

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution savedBase savedOffset enteredFrame
  frame_saved_outside frame_saved_word returnCode rangeEvents restoredState restored_stack_and_link
  restored_status restored_live restored_direction restored_register return_run frameReturnEvents frame_return_events)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def expandScratchWritten (b : ExpandBuffers) (info : ByteList) : Region :=
  regionSlice b.scratch 8 (121 + info.bytes.size)

def expandOutputWritten (b : ExpandBuffers) (length : Nat) : Region :=
  regionSlice b.output 8 (16 + length)

structure ExpandResult (b : ExpandBuffers) (s out : Cpu) (prk info : ByteList) (length : Nat)
    (protectedCells : Val → Prop) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (expandStatus b prk info length)
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  direction : out.flags.df = false
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  failure : expandStatus b prk info length ≠ 0 →
    ∀ p, protectedCells p → ¬ (savedFrame s).Contains p → out.mem.read p = s.mem.read p
  success : expandStatus b prk info length = 0 →
    EncodedByteList (byteView out.mem) b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩
  frame : ∀ p, protectedCells p → ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → out.mem.read p = s.mem.read p
  scratchSize : expandStatus b prk info length = 0 →
    out.mem.readSize .q (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  scratchInfo : expandStatus b prk info length = 0 →
    ∀ i : Fin info.bytes.size, out.mem.read (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
      info.bytes[i.val]!.toBitVec
  scratchInner : expandStatus b prk info length = 0 →
    ∀ prev, hkdfBlockCount length = prev + 1 →
      EncodedByteList (byteView out.mem) (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  zeroFrame : length = 0 → expandStatus b prk info length = 0 →
    ∀ p, protectedCells p → ¬ b.stack.Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 8 8).Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 128 info.bytes.size).Contains p →
      ¬ (expandOutputWritten b length).Contains p → out.mem.read p = s.mem.read p


theorem ExpandLocalCall.return_from {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    {pre t : Cpu} {events} (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (through : LinkedExecution base au pre events t)
    (pc : t.rip = routineAddress base expand + 0x1d0#64)
    (sp : t.regs.get .rsp = localStack s) (live : t.ms = none) (df : t.flags.df = false)
    (savedBytes : ∀ p, (savedFrame s).Contains p → t.mem.read p = (enteredFrame .hkdfExpand s).mem.read p)
    (linkRead : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    let out := restoredState t 104#64 4
    LinkedExecution base au t (rangeEvents (returnCode 104#64 4) t) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = false ∧ out.mem = t.mem ∧ out.regs.get .rax = t.regs.get .rax ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) := by
  let out := restoredState t 104#64 4
  have baseSaved : t.regs.get .rsp + 104#64 = savedBase s := by
    rw [sp, localStack, savedBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have baseLink : t.regs.get .rsp + 104#64 + 48#64 = s.regs.get .rsp := by
    rw [BitVec.add_assoc, sp, localStack]
    exact BitVec.sub_add_cancel _ 152#64
  have savedAndReturn : ∀ j < 56, canonical (t.regs.get .rsp + 104#64 + BitVec.ofNat 64 j) = true ∧
      au.readable (t.regs.get .rsp + 104#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [baseSaved]
    have fits : (extra + 112) + 56 ≤ b.stack.bytes := by rw [c.stack_bytes]
    have region := regionSlice_valid b.stack (extra + 112) 56 c.valid.stack fits
    have addr : (regionSlice b.stack (extra + 112) 56).base = savedBase s :=
      congrArg Region.base ((c.top_slice 112 56 (by decide)))
    have inside := caller_region_contains_offset _ region j hj
    rw [← addr]
    have stack := regionSlice_inside _ _ _ c.valid.stack fits _ inside
    exact ⟨c.canonicalBuffers _ (.inr (.inr (.inr stack))), c.readableStack _ stack⟩
  have run := expand_epilogue_fetched base au t pc live df
    (through.keeps_routine expand loadedAt (fun i hi => (c.text i hi).2.2)) c.text savedAndReturn
  have effect := return_run t 104#64 4 live (by rw [baseLink, linkRead]; exact c.returnTarget)
  have same : LinkedExecution base au t (rangeEvents (returnCode 104#64 4) t) out := by
    rw [effect] at run
    exact run
  obtain ⟨outSP, outPC, memory⟩ := restored_stack_and_link t 104#64 4
  refine ⟨same, ?_, ?_, (restored_live _ _ _).trans live, (restored_direction _ _ _).trans df,
    memory, restored_status _ _ _, ?_⟩
  · rw [outSP]
    change t.regs.get .rsp + 104#64 + (48#64 + 8#64) = _
    rw [← BitVec.add_assoc, baseLink]
  · rw [outPC, baseLink, linkRead]
  · intro i
    simp only [out, restored_register, baseSaved]
    apply Eq.trans _ (frame_saved_word .hkdfExpand s i)
    apply X86.Mem.readN_congr
    intro j hj
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply savedBytes
    have off : savedOffset i + j < 48 := by have := i.isLt; unfold savedOffset; omega
    exact caller_region_contains_offset (savedFrame s) c.saved_valid _ off

theorem ExpandCall.return_from {base au s b prk info length} (c : ExpandCall base au s b prk info length)
    {t : Cpu} {events} (through : LinkedExecution base au s events t)
    (pc : t.rip = routineAddress base expand + 0x1d0#64)
    (sp : t.regs.get .rsp = localStack s) (live : t.ms = none) (df : t.flags.df = false)
    (savedBytes : ∀ p, (savedFrame s).Contains p → t.mem.read p = (enteredFrame .hkdfExpand s).mem.read p)
    (linkRead : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    let out := restoredState t 104#64 4
    LinkedExecution base au t (rangeEvents (returnCode 104#64 4) t) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = false ∧ out.mem = t.mem ∧ out.regs.get .rax = t.regs.get .rax ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) :=
  c.toExpandLocalCall.return_from c.loaded through pc sp live df savedBytes linkRead

theorem ExpandLocalCall.failure_with_events {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 34 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack s) := by
  obtain ⟨checked, events, prefixRun, bound, result, shape⟩ := c.preflight_with_events
  obtain ⟨status, eq⟩ := Nat.exists_eq_succ_of_ne_zero failure
  have path := result.next
  rw [eq] at path
  have link : checked.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [result.memory]
    apply X86.Mem.readN_congr
    intro j hj
    change j < 8 at hj
    apply frame_saved_outside
    apply caller_outside_delta (savedFrame s) c.saved_valid
    intro on
    have bytes := c.stack_bytes
    have valid := regionSlice_valid b.stack (extra + 160) 8 c.valid.stack (by first | decide | omega)
    have slot : (returnSlot s).Contains (s.regs.get .rsp + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ (c.return_slice.symm ▸ valid) _ hj
    exact regionSlices_disjoint _ (extra + 112) 48 (extra + 160) 8 c.valid.stack (by first | decide | omega) (by first | decide | omega) _
      ⟨c.saved_slice ▸ on, c.return_slice ▸ slot⟩
  obtain ⟨back, sp, pc, live, df, memory, value, saved⟩ :=
    c.return_from c.loaded prefixRun path.1 result.sp result.live result.direction
      (fun p _ => congrArg (·.read p) result.memory) link
  refine ⟨_, _, prefixRun.append back, ?_, ⟨value.trans (path.2.trans (congrArg (BitVec.ofNat 64) eq.symm)),
    sp, pc, live, df, saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have count : (rangeEvents (returnCode 104#64 4) checked).length = 8 := rfl
    rw [List.length_append, count]
    omega
  · intro _ p _ outside
    rw [memory, result.memory]
    exact frame_saved_outside .hkdfExpand s p (caller_outside_delta (savedFrame s) c.saved_valid _ outside)
  · intro success
    exact (failure success).elim
  · intro p _ outside _ _
    rw [memory, result.memory]
    exact frame_saved_outside .hkdfExpand s p (caller_outside_delta (savedFrame s) c.saved_valid _
      (fun h => outside (c.saved_inside p h)))
  · exact fun ok => (failure ok).elim
  · exact fun ok => (failure ok).elim
  · exact fun ok => (failure ok).elim
  · exact fun _ ok => (failure ok).elim
  · have trace := frame_return_events .hkdfExpand checked result.live
    change rangeEvents (returnCode 104#64 4) checked = frameReturnEvents .hkdfExpand checked.rip (checked.regs.get .rsp) at trace
    rw [shape, trace, path.1, result.sp]

theorem ExpandCall.failure_with_events {base au s b prk info length} (c : ExpandCall base au s b prk info length)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 34 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack s) :=
  c.toExpandLocalCall.failure_with_events failure

theorem ExpandLocalCall.failure_execution {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 34 ∧
      ExpandResult b s out prk info length (fun _ => True) := by
  obtain ⟨out, events, run, bound, result, _⟩ := c.failure_with_events failure
  exact ⟨out, events, run, bound, result⟩

theorem ExpandCall.failure_execution {base au s b prk info length} (c : ExpandCall base au s b prk info length)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 34 ∧
      ExpandResult b s out prk info length (fun _ => True) :=
  c.toExpandLocalCall.failure_execution failure

end Crypto.HKDFSHA256.X86_64
