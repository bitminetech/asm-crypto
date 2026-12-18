import Proofs.BlsSimpleSwu.ARMRun
import Proofs.BlsSimpleSwu.ARMReturn

namespace Crypto.BlsSimpleSwu.ARM64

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
  | .success => 612
  | .failure => 648

private theorem ExitLane.checked (lane : ExitLane) : Checked lane.offset (finish lane.status) := by
  cases lane <;> decide +kernel

private theorem frame_reads {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (i : Fin 12) :
    s.mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have read := caller_region_read s.mem (saveArea c.cpu) (local_valid c 2336 96 (by decide))
    (fun p held => ctx.read p (c.readFrame p (local_inside c 2336 96 (by decide) held)))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have bound := i.isLt; omega)
  rwa [save_area] at read

private theorem saved_regs {base : Address} (c : Invocation base) {s : State}
    (saved : ∀ p, (saveArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p)
    (i : Fin 12) :
    s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have word := word_of_same_cells (saveArea c.cpu) (local_valid c 2336 96 (by decide)) (8 * i.val)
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


theorem exit_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (lane : ExitLane) {s t : State}
    (sa : Cursor base a.cpu s lane.offset) (sb : Cursor base b.cpu t lane.offset)
    (ca : Context base a.cpu s) (cb : Context base b.cpu t)
    (fa : ∀ p, (saveArea a.cpu).Contains p → s.mem.cells p = (frameMem a.cpu 96#64).cells p)
    (fb : ∀ p, (saveArea b.cpu).Contains p → t.mem.cells p = (frameMem b.cpu 96#64).cells p) :
    ∃ ev, ev.length = 9 ∧
      LinkedExecution (imageAt base) s ev (returned lane.status s) ∧
      LinkedExecution (imageAt base) t ev (returned lane.status t) ∧
      Returned lane.status a.cpu s ∧ Returned lane.status b.cpu t := by
  obtain ⟨pa,ra⟩ := exit_call_traced a lane sa ca fa
  obtain ⟨pb,rb⟩ := exit_call_traced b lane sb cb fb
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pc := sa.pc.trans sb.pc.symm
  have sp := sa.stack.trans (work.trans sb.stack.symm)
  rw [← pc,← sp,← same.returnAddress] at pb
  exact ⟨_,rfl,pa,pb,ra,rb⟩

#print axioms exit_call_traced
#print axioms exit_pair

end Crypto.BlsSimpleSwu.ARM64
