import Proofs.BlsG2Uncompress.ARMLocalMemory
import Proofs.BlsG2Uncompress.ARMReturn

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation caller_region_read runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word)

inductive ExitLane where
  | success | failure

def ExitLane.status : ExitLane → BitVec 16
  | .success => 0
  | .failure => 10

def ExitLane.offset : ExitLane → Nat
  | .success => 0x2cc
  | .failure => 0x2f0

private theorem ExitLane.checked (lane : ExitLane) : Checked lane.offset (finish lane.status) := by
  cases lane <;> decide +kernel

private theorem frame_reads {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (i : Fin 12) :
    s.mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have read := caller_region_read s.mem (saveArea c.cpu) (local_valid c 1728 96 (by decide))
    (fun p held => ctx.read p (c.readFrame p (local_inside c 1728 96 (by decide) held)))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have bound := i.isLt; omega)
  rwa [save_area] at read

private theorem saved_regs {base : Address} (c : Invocation base) {s : State}
    (saved : ∀ p, (saveArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p)
    (i : Fin 12) :
    s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have word := word_of_same_cells (saveArea c.cpu) (local_valid c 1728 96 (by decide)) (8 * i.val)
    (by change 8 * i.val + 8 ≤ 96; have bound := i.isLt; omega) saved
  rw [save_area] at word
  exact word.trans (writeWords_word c.cpu.mem (c.cpu.sp - 96#64)
    (fun j => c.cpu.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide))

theorem exit_call_traced {base : Address} (c : Invocation base) (lane : ExitLane) {s : State}
    (cur : Cursor base c.cpu s lane.offset) (ctx : Context base c.cpu s)
    (saved : ∀ p, (saveArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    LinkedExecution (imageAt base) s (returnEvents s.pc s.sp (c.cpu.readReg64 .lr)) (returned lane.status s) ∧
      Returned lane.status c.cpu s := by
  have fin := finish_effect lane.status c.cpu s cur.stack c.alignedSP cur.live
    (frame_reads c ctx) (saved_regs c saved)
  obtain ⟨events, replay, checked⟩ := wrapper_segment lane.checked cur.pc (ctx.loaded .wrapper) fin.live
  have trace := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans fin.events
  exact ⟨trace ▸ checked, fin⟩

theorem exit_call {base : Address} (c : Invocation base) (lane : ExitLane) {s : State}
    (cur : Cursor base c.cpu s lane.offset) (ctx : Context base c.cpu s)
    (saved : ∀ p, (saveArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    ∃ events, LinkedExecution (imageAt base) s events (returned lane.status s) ∧ Returned lane.status c.cpu s := by
  obtain ⟨path, result⟩ := exit_call_traced c lane cur ctx saved
  exact ⟨_, path, result⟩

#print axioms exit_call_traced
#print axioms exit_call

end Crypto.BlsG2Uncompress.ARM64
