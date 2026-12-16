import Proofs.KzgFft.RISCVCallTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Registers (c : Context) (s : CPU) : Prop where
  stack : s.reg 2#5 = c.frame.low
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = BitVec.ofNat 64 c.req.n
  roots : s.reg 19#5 = c.req.table
  flag : s.reg 20#5 = if c.req.inverse then 1#64 else 0#64

def Parameters (c : Context) (s : CPU) (i : Coords) (op : Field) :=
  first s op = (op.left c.req c.frame i).base ∧ second s op = (op.right c.req c.frame i).base ∧
    third s op = (op.dest c.req c.frame i).base

structure Kept (s t : CPU) : Prop where
  depth : t.reg 21#5 = s.reg 21#5
  stride : t.reg 22#5 = s.reg 22#5
  index : t.reg 23#5 = s.reg 23#5
  low : t.reg 24#5 = s.reg 24#5
  high : t.reg 25#5 = s.reg 25#5

structure Running (c : Context) (s : CPU) : Prop where
  active : Active c s
  regs : Registers c s

structure Launch (c : Context) (k : Field) (s u : CPU) : Prop where
  start : Running c s
  path : c.Path s (callEvents k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.pc = receiver c.base k
  stack : u.reg 2#5 = c.frame.low
  ret : u.reg 1#5 = link c.base k
  left : u.reg 10#5 = first s k
  right : u.reg 11#5 = second s k
  dest : u.reg 12#5 = third s k
  result : u.reg 9#5 = s.reg 9#5
  point : u.reg 18#5 = s.reg 18#5
  poly : u.reg 19#5 = s.reg 19#5
  value : u.reg 20#5 = s.reg 20#5
  roots : u.reg 21#5 = s.reg 21#5
  factors : u.reg 22#5 = s.reg 22#5
  inverse : u.reg 23#5 = s.reg 23#5
  cursor : u.reg 24#5 = s.reg 24#5
  root : u.reg 25#5 = s.reg 25#5

variable {c d : Context} {s t u v : CPU} {k : Field} {i : Coords} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered k (prepared k s)) := by
  have a := prepare_effect k s
  have st := a.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.1
  obtain ⟨pc,ret,m,regs⟩ := call_transfer c.base k (prepared k s) (a.positioned p)
  refine ⟨h,call_path h.active.ready p,?_,pc,(regs _ (by decide)).trans st,ret,
    (regs 10#5 (by decide)).trans a.1,
    (regs 11#5 (by decide)).trans a.2.1,
    (regs 12#5 (by decide)).trans a.2.2.1,
    (regs 9#5 (by decide)).trans a.2.2.2.2.2.2.2.1,
    (regs 18#5 (by decide)).trans a.2.2.2.2.2.2.2.2.1,
    (regs 19#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.1,
    (regs 20#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.1,
    (regs 21#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 22#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 23#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs 24#5 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    (regs 25#5 (by decide)).trans a.2.2.2.2.2.2.1⟩
  · intro q _
    exact congrArg (fun m : Arm64.Memory => m.cells q) (m.trans mem)

theorem Launch.active (h : Launch c k s u) : Active c u := by
  have g := h.start.active.ready.layout.good.isolated
  exact h.start.active.step h.path (Preserved.stack h.store g.1 g.2.2.2)

theorem Launch.field (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (r : Parameters c s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,
    h.left.trans r.1,h.right.trans r.2.1,h.dest.trans r.2.2⟩

theorem Launch.inputs (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks op hi
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.Fft.RISCV64
