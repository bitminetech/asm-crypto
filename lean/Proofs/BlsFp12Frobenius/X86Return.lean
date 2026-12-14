import Proofs.BlsFp12Frobenius.X86Loop
import Proofs.BlsFp12Frobenius.X86Platform

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg Event platformState)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register restored_live returnCode
  savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory)
open Crypto.BlsFp12Mul (values element whole)

structure Return (initial out : Cpu) : Prop where
  value : values (byteView out.mem) (output initial) = reference (element (byteView initial.mem) (input initial))
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  platform : platformState out = platformState initial
  frame : ∀ p, ¬(X86_64.stack initial).Contains p → ¬(whole (output initial)).Contains p →
    (byteView out.mem).cells p = (byteView initial.mem).cells p

def Transcript {base : Val} (c : Invocation base) (events : List Event) : Prop :=
  ∃ loop before, LoopPosition base c.cpu loop 6 ∧ LoopTrace c 6 loop before ∧
    events = before ++ observeOps Fragment.leave.ops loop

attribute [local irreducible] execute

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem return_from_loop {base : Val} (c : Invocation base) {s : Cpu} {earlier : List Event}
    (prior : Path base c.authority c.cpu earlier s) (ready : LoopPosition base c.cpu s 6)
    (trace : LoopTrace c 6 s earlier) :
    ∃ out events, Path base c.authority c.cpu events out ∧ Return c.cpu out ∧ Transcript c events := by
  let out := execute (returnCode 104#64 4) s
  have address : s.regs.get .rsp + 104#64 + 48#64 = c.cpu.regs.get .rsp := by
    rw [ready.pointers.stack, scratch]
    bv_omega
  have atLink : s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [address, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have inside : (link c.cpu).Contains (c.cpu.regs.get .rsp + BitVec.ofNat 64 j.val) :=
      caller_region_contains_offset _ c.linkValid _ j.isLt
    exact ready.pref.outside _ (fun hit => c.stackLink _ ⟨hit, inside⟩)
      (fun hit => c.outputLink _ ⟨hit, inside⟩)
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true := by rw [atLink]; exact c.initialReturn
  have restored : out = restoredState s 104#64 4 := caller_leave_execution s 104#64 4 ready.live target
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link s 104#64 4
  have outSP : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
    rw [restored, sp, ready.pointers.stack, scratch]
    bv_omega
  have outPC : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by rw [restored, pc, atLink]
  have outMem : out.mem = s.mem := restored ▸ mem
  have live : out.ms = none := by rw [restored, restored_live]; exact ready.live
  have valuesSaved (i : Fin 6) : out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    rw [restored, restored_register]
    have basePtr : s.regs.get .rsp + 104#64 = (spill c.cpu).base := by
      rw [ready.pointers.stack, scratch, spill_base]
      bv_omega
    have stored := frame_saved_word .entry c.cpu i
    rw [frame_saved_memory, ← show (spill c.cpu).base = savedBase c.cpu from spill_base _] at stored
    rw [← stored, basePtr, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ready.saved _ (caller_region_contains_offset _ (spill_valid c) _ (by
      change 8 * (5 - i.val) + j.val < 48
      have := i.isLt; have := j.isLt
      omega))
  have point : s.rip = base + BitVec.ofNat 64 Fragment.leave.offset := by simpa [Fragment.offset] using ready.pc
  obtain ⟨suffix, path, _, _, exactObs⟩ := local_fragment c .leave point (prior.loaded c c.placed .wrapper)
    (leave_grants c ready.live ready.pointers.stack) live
  have finishing := prior.append path
  have zero : out.regs.get .rax = 0#64 := by
    rw [restored, Crypto.HMACSHA256.X86_64.restored_status]
    exact ready.status (by decide)
  refine ⟨out, _, finishing, ⟨?_, outPC, outSP, live, zero, valuesSaved, finishing.platform, ?_⟩, ⟨s, earlier, ready, trace, ?_⟩⟩
  · rw [outMem]
    exact ready.pref.reference c.reduced
  · rw [outMem]
    exact ready.pref.outside
  · rw [exactObs]

theorem linked_return {base : Val} (c : Invocation base) :
    ∃ out events, Path base c.authority c.cpu events out ∧ Return c.cpu out ∧ Transcript c events := by
  obtain ⟨state, events, prior, ready, trace⟩ := loop_complete c
  exact return_from_loop c prior ready trace

#print axioms linked_return

end Crypto.BlsFp12Frobenius.X86_64
