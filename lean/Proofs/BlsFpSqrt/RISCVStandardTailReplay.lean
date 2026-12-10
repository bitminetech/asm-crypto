import Proofs.BlsFpSqrt.RISCVStandardAtTail
import Proofs.BlsFpSqrt.RISCVStandardCopyReplay
import Proofs.BlsFpSqrt.RISCVCopyGrants

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (copied copySetup copy_result finish finish_grants reported run_finish copy_accesses)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.BlsG1Neg.RISCV64 (copyIterations)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants DataGrants execute Op)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem untouched_reg (ops : List Op) (s : CPU) (r : Reg)
    (safe : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (execute tail (op.step s)).reg r = _
    exact (ih _ (fun i h => safe i (List.mem_cons_of_mem _ h))).trans
      (op.keeps_register s r (safe op List.mem_cons_self))

theorem copied_stack (s : CPU) : (copied s).reg 2#5 = s.reg 2#5 := by
  apply untouched_reg
  decide +kernel

private theorem setup_copy (s : CPU) :
    (execute copySetup s).reg 29#5 = s.reg 2#5 ∧ (execute copySetup s).reg 30#5 = s.reg 9#5 ∧
    (execute copySetup s).reg 7#5 = 6#64 ∧ (execute copySetup s).pc = s.pc + 6#64 ∧
    (execute copySetup s).mem = s.mem := by
  simp (config := {decide := true}) [copySetup, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc]
  exact Crypto.RISCV64.reg_zero s

private theorem copying_grants {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s)
    (success : accepted c.cpu = true) : DataGrants (copyIterations 6) (execute copySetup s) := by
  obtain ⟨src, dst, _, _, mem⟩ := setup_copy s
  apply copy_accesses 6 _
  · rw [src, ready.stack]
    exact candidate_aligned c
  · rw [dst, ready.destination]
    exact c.output.aligned
  · rw [mem, src, ready.stack]
    have full := caller_region_read c.cpu.mem (candidateArea c.cpu) (candidate_valid c)
      (fun p h => c.stackRead p (regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide) p h))
      0 48 (by change 0 + 48 ≤ 48; decide)
    exact ready.read _ _ (by simpa only [BitVec.add_zero] using full)
  · rw [mem, dst, ready.destination]
    have allows : ∀ p, (outputArea c.cpu).Contains p → s.mem.canWrite p 1 = true := by
      intro p atOutput
      have original := c.outputWrite p atOutput
      change s.mem.allPerm _ p 1 = true
      change c.cpu.mem.allPerm _ p 1 = true at original
      rw [Crypto.ARM64.Imported.allPerm_true_iff] at original ⊢
      intro i fit
      rw [ready.permission]
      exact original i fit
    have full := caller_region_write s.mem (outputArea c.cpu) c.output.extent allows 0 48 (by change 0 + 48 ≤ 48; decide)
    simpa only [BitVec.add_zero] using full

private theorem saved_slot_granted {base : Addr} (c : Invocation base) (t : CPU)
    (stack : t.reg 2#5 = (candidateArea c.cpu).base)
    (reads : ∀ p n, c.cpu.mem.canRead p n = true → t.mem.canRead p n = true)
    (slot : FrameSlot) (inside : slot ∈ frameSlots) :
    (Access.read (slot.address .hkdfExpand t) .double).permitted t.mem = true := by
  have bound : slot.index < 13 := by
    have checked : (frameSlots.all (fun s => decide (s.index < 13))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ inside)
  rw [FrameSlot.address, stack]
  apply read_grant t.mem (⟨(candidateArea c.cpu).base, 208⟩ : Region) ?_ (candidate_aligned c)
    ?_ _ (by change (96 + 8 * slot.index) % 8 = 0; omega)
    (by change 96 + 8 * slot.index + 8 ≤ 208; omega)
  · exact regionSlice_valid (frame c.cpu) 1008 208 c.frame_valid (by change 1008 + 208 ≤ 1216; decide)
  · intro p held
    exact reads p 1 (c.stackRead p (regionSlice_inside (frame c.cpu) 1008 208 c.frame_valid
      (by change 1008 + 208 ≤ 1216; decide) p held))

def tailProgram (ok : Bool) : List Op :=
  if ok then copySetup ++ (copyIterations 6 ++ finish 0) else finish 10

def finalSource (s : CPU) (ok : Bool) : CPU := if ok then copied s else s

def finalState (s : CPU) (ok : Bool) : CPU :=
  Crypto.HMACSHA256.RISCV64.restoredFrame .hkdfExpand (reported (finalSource s ok) (if ok then 0 else 10))

private theorem finish_success_replays {base : Addr} {s : CPU} (pc : s.pc = base + 122#64)
    (code : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s)
    (grant : DataGrants (finish 0) s) :
    ∃ events, Replay riscvInstructions base s (finish 0) events (execute (finish 0) s) :=
  wrapper_fragment (off := 122) spans_checked.2.2.2.2.2.2.2.1 pc code rights grant

private theorem finish_failure_replays {base : Addr} {s : CPU} (pc : s.pc = base + 154#64)
    (code : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s)
    (grant : DataGrants (finish 10) s) :
    ∃ events, Replay riscvInstructions base s (finish 10) events (execute (finish 10) s) :=
  wrapper_fragment (off := 154) spans_checked.2.2.2.2.2.2.2.2 pc code rights grant

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem tail_replay {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s)
    (code : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s) :
    ∃ events, Replay riscvInstructions base s (tailProgram (accepted c.cpu)) events (finalState s (accepted c.cpu)) := by
  cases ok : accepted c.cpu
  · have pc : s.pc = base + 154#64 := by rw [ready.pc, ok]; rfl
    have canRead := saved_slot_granted c s ready.stack ready.read
    obtain ⟨events, tail⟩ := finish_failure_replays pc code rights (finish_grants s 10 canRead)
    have out : execute (finish 10) s = finalState s false := run_finish s 10
    exact ⟨events, out ▸ tail⟩
  · have pc : s.pc = base + 98#64 := by rw [ready.pc, ok]; rfl
    obtain ⟨prefixEvents, prefixRun⟩ := wrapper_fragment spans_checked.2.2.2.2.2.1 pc code rights
      (show DataGrants copySetup s from ⟨rfl, rfl, rfl, trivial⟩)
    have keep := prefixRun.keeps_code code rights
    have fields := setup_copy s
    have site : (execute copySetup s).pc = base + 104#64 := by rw [fields.2.2.2.1, pc, BitVec.add_assoc]; rfl
    obtain ⟨copyEvents, copiedRun⟩ := copy_replay 6 _ fields.2.2.1 (by decide) site keep.1 keep.2
      (copying_grants ready ok)
    have toCopy : execute (copyIterations 6) (execute copySetup s) = copied s := by
      unfold copied
      rw [execute_append]
    have work : Replay riscvInstructions base (execute copySetup s) (copyIterations 6) copyEvents (copied s) :=
      toCopy ▸ copiedRun
    have keepCopy := work.keeps_code keep.1 keep.2
    have atFinish : (copied s).pc = base + 122#64 := by rw [(copy_result s).pc, pc, BitVec.add_assoc]; rfl
    have stack := (copied_stack s).trans ready.stack
    have canRead := saved_slot_granted c (copied s) stack (fun p n h => copy_read ready p n (ready.read p n h))
    obtain ⟨last, tail⟩ := finish_success_replays atFinish keepCopy.1 keepCopy.2 (finish_grants _ _ canRead)
    have joined := prefixRun.append (work.append tail)
    have out : execute (finish 0) (copied s) = finalState s true := run_finish (copied s) 0
    exact ⟨prefixEvents ++ (copyEvents ++ last), out ▸ joined⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
