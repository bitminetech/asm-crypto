import Proofs.BlsSimpleSwu.RISCVPath
import Proofs.BlsSimpleSwu.RISCVWindows

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure ChildExit (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5

structure Wrote (base : Addr) (origin before after : CPU) (site : CallSite)
    (i : Fin 9) (v : Value) : Prop extends LocalState base origin after (site.offset + 4) where
  value : read (layout origin) after.mem (.work i) = v
  kept : ∀ p, ¬(layout origin).child.Contains p →
    ¬((Operand.work i).region (layout origin)).Contains p → after.mem.cells p = before.mem.cells p

variable {base : Addr} {s t : CPU} {site : CallSite} {i : Fin 9} {v : Value}

theorem Wrote.other (c : Invocation base) (w : Wrote base c.cpu s t site i v)
    (a : Operand) (ne : Operand.work i ≠ a) :
    read (layout c.cpu) t.mem a = read (layout c.cpu) s.mem a :=
  preserves_read (layout_valid c.toResources) ne w.kept


theorem child_exit (pc : t.pc = s.reg 1) (stack : t.reg 2#5 = s.reg 2#5)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) :
    ChildExit s t := ⟨pc, stack, saved 2, saved 3, saved 4⟩

theorem ChildExit.cursor {origin : CPU} (exit : ChildExit (entered site base s) t)
    (h : Cursor base origin s site.start) : Cursor base origin t (site.offset + 4) := by
  have a := entered_effect site base s
  exact ⟨exit.pc.trans a.link, exit.stack.trans (a.stack.trans h.stack),
    exit.output.trans (a.output.trans h.outputPointer), exit.input.trans (a.input.trans h.inputPointer),
    exit.table.trans (a.table.trans h.table)⟩

theorem LocalState.write (c : Invocation base) (h : LocalState base c.cpu s site.start)
    (exit : ChildExit (entered site base s) t) {ev : List (List Access)}
    (path : Path c.cpu (entered site base s) ev t)
    (value : read (layout c.cpu) t.mem (.work i) = v)
    (keep : ∀ p, ¬(layout c.cpu).child.Contains p →
      ¬((Operand.work i).region (layout c.cpu)).Contains p →
      t.mem.cells p = (entered site base s).mem.cells p) :
    Wrote base c.cpu s t site i v := by
  have mem := (entered_effect site base s).memory
  have a := path.stable
  have retained (p : Addr) (away : ¬(layout c.cpu).child.Contains p)
      (other : ¬((Operand.work i).region (layout c.cpu)).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [keep p away other, mem]
  refine ⟨h.advance (c := c) (exit.cursor h.cursor) ?_ ?_ ?_, value, retained⟩
  · intro p; rw [a.perm, mem]
  · intro p n allowed; exact a.read p n (by rw [mem]; exact allowed)
  · intro p outside
    exact retained p (fun m => outside (nonsaved c 0 1552 (by decide) m))
      (fun m => outside (nonsaved c 1552 880 (by decide) (work_member c i m)))

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  inputAddress : a.reg 11#5 = b.reg 11#5
  outputAddress : a.reg 10#5 = b.reg 10#5
  link : a.reg 1#5 = b.reg 1#5
  value : parameter a = parameter b

theorem SamePublic.refl (s : CPU) : SamePublic s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem operand_same {a b : CPU} (same : SamePublic a b) (op : Operand) :
    op.addr (layout a) = op.addr (layout b) := by
  cases op with
  | input => exact same.inputAddress
  | coeff i => exact congrArg (fun pc => pc + BitVec.ofNat 64 riscvTableDelta +
      BitVec.ofNat 64 (96 * i.val)) same.pc
  | work i => exact congrArg (fun sp => sp - 992#64 + BitVec.ofNat 64 (96 * i.val)) same.stack

theorem entered_stack {a b : CPU} (same : SamePublic a b)
    (x : Cursor base a s site.start) (y : Cursor base b t site.start) :
    (entered site base s).reg 2#5 = (entered site base t).reg 2#5 := by
  rw [(entered_effect _ _ _).stack, (entered_effect site base t).stack, x.stack, y.stack]
  exact congrArg (· - 992#64) same.stack

#print axioms Wrote.other
#print axioms child_exit
#print axioms ChildExit.cursor
#print axioms LocalState.write
#print axioms SamePublic.refl
#print axioms operand_same
#print axioms entered_stack

end Crypto.BlsSimpleSwu.RISCV64
