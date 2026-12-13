import Proofs.KzgShiftVals.ARMLoop
import Proofs.KzgFrInverse.ARMRestoration

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_contains_offset addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister frameMem read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def deallocated (s : State) : State :=
  ((s.writeReg64 .x0 0).writeReg64 .sp (s.sp + 64#64)).setPC (s.pc + 8#64)

theorem release_effect (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x0 0 0, .addSubImm .W64 .ADD .sp .sp 64 false] s = deallocated s := by
  simp [deallocated, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, execMoveWide, BitVec.add_assoc,
    State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC]

private theorem released_stack {base : Word} {c : Invocation base} {s : State} (loop : LoopAt c s c.n) :
    (deallocated (tested s)).sp = (savedArea c.cpu).base := by
  change (tested s).sp + 64#64 = c.cpu.sp - 96#64
  rw [tested_stack, loop.stack]
  change c.cpu.sp - 160#64 + 64#64 = _
  have size : 96#64 + 64#64 = 160#64 := by decide +kernel
  have parts := (BitVec.sub_sub c.cpu.sp 96#64 64#64).trans (congrArg (c.cpu.sp - ·) size)
  exact (congrArg (· + 64#64) parts.symm).trans (BitVec.sub_add_cancel _ _)

theorem return_grants {base : Word} {c : Invocation base} {s : State} (loop : LoopAt c s c.n) :
    Restoration c.cpu (deallocated (tested s)) := by
  have stack := released_stack loop
  have same : (deallocated (tested s)).mem = s.mem := tested_memory s
  have reserved : 96 ≤ c.cpu.sp.toNat := by have := c.stackSpace; omega
  have mod16 : (deallocated (tested s)).sp.toNat % 16 = 0 :=
    (congrArg (fun x : Word => x.toNat % 16) stack).trans
      (stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide) reserved)
  have aligned : (deallocated (tested s)).spAligned = true := by
    simp only [State.spAligned, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    change ((deallocated (tested s)).sp &&& 15#64).toNat = 0
    rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact mod16
  refine ⟨stack, aligned, ?_, ?_⟩
  · intro i
    rw [same, stack]
    exact loop.memory.readings _ _ (caller_region_read _ _ (saved_valid c)
      (fun p member => c.stackReadable p (saved_inside c p member))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; omega))
  · intro i
    rw [same, stack]
    have sameWord : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        (entered c.cpu).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply loop.stackSaved
      exact caller_region_contains_offset _ (saved_valid c) _ (by change 8 * i.val + j.val < 96; omega)
    have stored : (entered c.cpu).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        c.cpu.readReg64 (savedRegister i.val) := by
      rw [(enter_fields c).memory, frameMem]
      exact writeWords_word c.cpu.mem (savedArea c.cpu).base (fun j => c.cpu.readReg64 (savedRegister j))
        12 i.val i.isLt (by decide)
    exact sameWord.trans stored

def returned (s : State) : State := runDecoded leave (tested s)

structure Returned {base : Word} (c : Invocation base) (before after : State)
    (trace : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) before trace after
  cost : trace.length = 11
  pc : after.pc = c.cpu.readReg64 .lr
  stack : after.sp = c.cpu.sp
  memory : after.mem = before.mem
  live : after.status = .Running
  zero : after.readReg64 .x0 = 0
  regs : ∀ i : Fin 12, after.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

theorem finish_linked {base : Word} {c : Invocation base} {s : State} (loop : LoopAt c s c.n) :
    ∃ trace, Returned c s (returned s) trace := by
  have shape : returned s = runDecoded (restoreCode 96#64) (deallocated (tested s)) := by
    change runDecoded ([.moveWide .W64 .MOVZ .x0 0 0, .addSubImm .W64 .ADD .sp .sp 64 false] ++ restoreCode 96#64) (tested s) = _
    rw [run_append, release_effect]
  obtain ⟨pc, stack, mem, status, saved⟩ := restore_effect (return_grants loop)
  have live : (returned s).status = .Running := by rw [shape, status]; exact (tested_live s).trans loop.live
  obtain ⟨head, headLength, test⟩ := test_linked loop
  have location : (tested s).pc = base + BitVec.ofNat 64 156 := by
    rw [tested_site loop, if_neg (Nat.lt_irrefl _)]
  obtain ⟨tail, replay, leavePath⟩ :=
    wrapper_fragment fragments_checked.2.2.2.2.2.2.2.2.2.2 location (test.keeps_code (loop.loaded .shift)) live
  refine ⟨head ++ tail, ⟨test.append leavePath, ?_, (congrArg State.pc shape).trans pc,
    (congrArg State.sp shape).trans stack, ?_, live, ?_, ?_⟩⟩
  · rw [List.length_append, headLength, replay.event_count]
    decide +kernel
  · exact (congrArg State.mem shape).trans (mem.trans (tested_memory s))
  · rw [shape]
    exact (decoded_register_frame (fun r => r == 0) (restoreCode 96#64)
      (deallocated (tested s)) (by decide +kernel)).regs 0#5 (by decide)
  · intro i
    exact (congrArg (fun t : State => t.readReg64 (savedRegister i.val)) shape).trans (saved i)

end Crypto.Kzg.ShiftVals.ARM64
