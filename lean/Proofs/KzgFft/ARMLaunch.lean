import Proofs.KzgFft.ARMCallTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Registers (c : Context) (s : State) : Prop where
  stack : s.sp = c.frame.low
  vals : s.readReg64 .x19 = c.req.vals
  size : s.readReg64 .x20 = BitVec.ofNat 64 c.req.n
  roots : s.readReg64 .x21 = c.req.table
  flag : s.readReg64 .x22 = if c.req.inverse then 1#64 else 0#64

def Parameters (c : Context) (s : State) (i : Coords) (op : Field) :=
  first s op = (op.left c.req c.frame i).base ∧ second s op = (op.right c.req c.frame i).base ∧
    third s op = (op.dest c.req c.frame i).base

structure Kept (s t : State) : Prop where
  depth : t.readReg64 .x23 = s.readReg64 .x23
  stride : t.readReg64 .x24 = s.readReg64 .x24
  index : t.readReg64 .x25 = s.readReg64 .x25
  low : t.readReg64 .x26 = s.readReg64 .x26
  high : t.readReg64 .x27 = s.readReg64 .x27

structure Running (c : Context) (s : State) : Prop where
  active : Active c s
  regs : Registers c s
  live : s.status = .Running

structure Launch (c : Context) (k : Field) (s u : State) : Prop where
  start : Running c s
  path : c.Path s (callEvents k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.pc = receiver c.base k
  stack : u.sp = c.frame.low
  ret : u.readReg64 .lr = link c.base k
  live : u.status = .Running
  left : u.readReg64 .x0 = first s k
  right : u.readReg64 .x1 = second s k
  dest : u.readReg64 .x2 = third s k
  result : u.readReg64 .x19 = s.readReg64 .x19
  point : u.readReg64 .x20 = s.readReg64 .x20
  poly : u.readReg64 .x21 = s.readReg64 .x21
  value : u.readReg64 .x22 = s.readReg64 .x22
  roots : u.readReg64 .x23 = s.readReg64 .x23
  factors : u.readReg64 .x24 = s.readReg64 .x24
  inverse : u.readReg64 .x25 = s.readReg64 .x25
  cursor : u.readReg64 .x26 = s.readReg64 .x26
  root : u.readReg64 .x27 = s.readReg64 .x27

variable {c d : Context} {s t u v : State} {k : Field} {i : Coords} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered k (prepared k s)) := by
  have a := prepare_effect k s
  have st := a.2.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.2.1
  have live := (prepared_live k s).trans h.live
  obtain ⟨pc,ret,sp,m,alive,regs⟩ := call_transfer c.base k (prepared k s) (a.positioned p)
  refine ⟨h,call_path h.active.ready p h.live,?_,pc,sp.trans st,ret,alive.trans live,
    (regs 0#5 (by decide)).trans a.1,
    (regs 1#5 (by decide)).trans a.2.1,
    (regs 2#5 (by decide)).trans a.2.2.1,
    (regs 19#5 (by decide)).trans a.2.2.2.2.2.2.2.2.1,
    (regs 20#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.1,
    (regs 21#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.1,
    (regs 22#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 23#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 24#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 25#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 26#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    (regs 27#5 (by decide)).trans a.2.2.2.2.2.2.2.1⟩
  · intro q _
    exact congrArg (fun m : Arm64.Memory => m.cells q) (m.trans mem)

theorem Launch.active (h : Launch c k s u) : Active c u := by
  have g := h.start.active.ready.layout.good.isolated
  exact h.start.active.step h.path (Preserved.stack h.store g.1 g.2.2.2)

theorem Launch.field (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (r : Parameters c s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,h.live,
    h.left.trans r.1,h.right.trans r.2.1,h.dest.trans r.2.2⟩

theorem Launch.inputs (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks op hi
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.Fft.ARM64
