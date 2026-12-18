import Proofs.BlsSimpleSwu.ARMLayout

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

structure Wrote (base : Address) (origin before after : State) (site : CallSite)
    (i : Fin 9) (v : Value) : Prop extends LocalState base origin after (site.offset + 4) where
  value : read (layout base origin) after.mem (.work i) = v
  kept : ∀ p, ¬(layout base origin).child.Contains p →
    ¬((Operand.work i).region (layout base origin)).Contains p → after.mem.cells p = before.mem.cells p

variable {base : Address} {s t : State} {site : CallSite} {i : Fin 9} {v : Value}

theorem Wrote.other (c : Invocation base) (w : Wrote base c.cpu s t site i v)
    (a : Operand) (ne : Operand.work i ≠ a) :
    read (layout base c.cpu) t.mem a = read (layout base c.cpu) s.mem a :=
  preserves_read (layout_valid c) ne w.kept

theorem LocalState.write (c : Invocation base) (h : LocalState base c.cpu s site.start)
    (exit : ChildExit site s t) {ev : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (entered site s) ev t)
    (value : read (layout base c.cpu) t.mem (.work i) = v)
    (keep : ∀ p, ¬(layout base c.cpu).child.Contains p →
      ¬((Operand.work i).region (layout base c.cpu)).Contains p →
      t.mem.cells p = (entered site s).mem.cells p) :
    Wrote base c.cpu s t site i v := by
  refine ⟨LocalState.advance c h exit path ?_, value, ?_⟩
  · intro p outside
    exact keep p (fun m => outside (nonsaved c 0 1456 (by decide) m))
      (fun m => outside (nonsaved c 1456 880 (by decide) (work_member c i m)))
  · intro p away other
    exact (keep p away other).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) (entered_effect site base s h.cursor.pc).memory)

#print axioms Wrote.other
#print axioms LocalState.write

end Crypto.BlsSimpleSwu.ARM64
