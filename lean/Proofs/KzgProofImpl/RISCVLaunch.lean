import Proofs.KzgProofImpl.RISCVCallTrace

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Running (c : Context) (s : CPU) : Prop where
  active : Active c s
  regs : Registers c.entry s

structure Launch (c : Context) (k : Site) (s u : CPU) : Prop where
  start : Running c s
  path : c.Path s (callEvents k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.pc = receiver c.base k
  stack : u.reg 2#5 = c.frame.low
  ret : u.reg 1#5 = link c.base k
  left : u.reg 10#5 = first s k
  right : u.reg 11#5 = second s k
  dest : u.reg 12#5 = third s k
  settings : u.reg 9#5 = s.reg 9#5
  poly : u.reg 18#5 = s.reg 18#5
  z : u.reg 19#5 = s.reg 19#5
  work : u.reg 20#5 = s.reg 20#5
  proof : u.reg 21#5 = s.reg 21#5
  y : u.reg 22#5 = s.reg 22#5
  idx : u.reg 23#5 = s.reg 23#5
  aux : u.reg 24#5 = if k = .shift then s.reg 23#5 <<< 5 else s.reg 24#5
  aux2 : u.reg 25#5 = s.reg 25#5

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered k (prepared k s)) := by
  have a := prepare_effect k s
  have st := a.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.1
  obtain ⟨pc,ret,m,regs⟩ := transfer c.base k (prepared k s) (a.positioned p)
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
  have l := h.start.active.ready.layout
  refine h.start.active.step h.path (Preserved.stack h.store l.child ?_)
  have g := l.good.fits
  exact l.good.separate 0 c.frame.child (c.frame.bytes-c.frame.saved) c.frame.saved
    (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)

theorem Launch.field (h : Launch c op.site s u) (hi : i < 4096)
    (r : Cursor c.entry s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,
    h.left.trans r.operands.1,h.right.trans r.operands.2.1,h.dest.trans r.operands.2.2⟩

theorem Launch.inputs (h : Launch c op.site s u) (hi : i < 4096)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks hi op
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.ProofImpl.RISCV64
