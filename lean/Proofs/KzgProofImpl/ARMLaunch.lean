import Proofs.KzgProofImpl.ARMCallTrace

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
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

structure Running (c : Context) (s : State) : Prop where
  active : Active c s
  regs : Registers c.entry s
  live : s.status = .Running
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)

structure Launch (c : Context) (k : Site) (s u : State) : Prop where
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
  settings : u.readReg64 .x19 = s.readReg64 .x19
  poly : u.readReg64 .x20 = s.readReg64 .x20
  z : u.readReg64 .x21 = s.readReg64 .x21
  work : u.readReg64 .x22 = s.readReg64 .x22
  proof : u.readReg64 .x23 = s.readReg64 .x23
  y : u.readReg64 .x24 = s.readReg64 .x24
  idx : u.readReg64 .x25 = s.readReg64 .x25
  aux : u.readReg64 .x26 = s.readReg64 .x26
  aux2 : u.readReg64 .x27 = s.readReg64 .x27

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered k (prepared k s)) := by
  have a := prepare_effect k s
  have st := a.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.1
  have live := (prepared_live k s).trans h.live
  obtain ⟨pc,ret,sp,m,alive,regs⟩ := transfer c.base k (prepared k s) (a.positioned p)
  refine ⟨h,call_path h.active.ready p h.live,?_,pc,sp.trans st,ret,alive.trans live,
    (regs 0#5 (by decide)).trans a.1,
    (regs 1#5 (by decide)).trans a.2.1,
    (regs 2#5 (by decide)).trans a.2.2.1,
    (regs 19#5 (by decide)).trans a.2.2.2.2.2.2.2.1,
    (regs 20#5 (by decide)).trans a.2.2.2.2.2.2.2.2.1,
    (regs 21#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.1,
    (regs 22#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.1,
    (regs 23#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 24#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 25#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 26#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    (regs 27#5 (by decide)).trans a.2.2.2.2.2.2.1⟩
  · intro q _
    exact congrArg (fun m : Arm64.Memory => m.cells q) (m.trans mem)

theorem Launch.active (h : Launch c k s u) : Active c u := by
  have l := h.start.active.ready.layout
  refine h.start.active.step h.path (Preserved.stack h.store l.child ?_)
  have g := l.good.fits
  exact l.good.separate 0 c.frame.child (c.frame.bytes-c.frame.saved) c.frame.saved
    (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)

theorem Launch.field (h : Launch c op.site s u) (hi : i < 4096)
    (r : Cursor c.entry s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,h.live,h.start.mulCode,
    h.left.trans r.operands.1,h.right.trans r.operands.2.1,h.dest.trans r.operands.2.2⟩

theorem Launch.inputs (h : Launch c op.site s u) (hi : i < 4096)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks hi op
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.ProofImpl.ARM64
