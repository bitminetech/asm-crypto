import Proofs.KzgFft.X86CallTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Registers (c : Context) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = c.frame.low
  vals : s.regs.get .rbx = c.req.vals
  size : s.regs.get .rbp = BitVec.ofNat 64 c.req.n
  roots : s.regs.get .r12 = c.req.table
  flag : s.regs.get .r13 = if c.req.inverse then 1#64 else 0#64

def Parameters (c : Context) (s : Cpu) (i : Coords) (op : Field) :=
  first s op = (op.left c.req c.frame i).base ∧ second s op = (op.right c.req c.frame i).base ∧
    third s op = (op.dest c.req c.frame i).base

structure Kept (s t : Cpu) : Prop where
  depth : t.regs.get .r14 = s.regs.get .r14
  stride : t.regs.get .r15 = s.regs.get .r15

structure Running (c : Context) (s : Cpu) : Prop where
  active : Active c s
  regs : Registers c s
  live : s.ms = none
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true

structure Launch (c : Context) (k : Field) (s u : Cpu) : Prop where
  start : Running c s
  path : c.Path s (callEvents c.adx k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.rip = receiver c.adx c.base k
  stack : u.regs.get .rsp = c.frame.low - 8#64
  ret : u.mem.readSize .q (u.regs.get .rsp) = link c.base k
  live : u.ms = none
  left : u.regs.get .rdi = first s k
  right : u.regs.get .rsi = second s k
  dest : u.regs.get .rdx = third s k
  result : u.regs.get .rbx = s.regs.get .rbx
  point : u.regs.get .rbp = s.regs.get .rbp
  poly : u.regs.get .r12 = s.regs.get .r12
  value : u.regs.get .r13 = s.regs.get .r13
  roots : u.regs.get .r14 = s.regs.get .r14
  factors : u.regs.get .r15 = s.regs.get .r15

variable {c d : Context} {s t u v : Cpu} {k : Field} {i : Coords} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.rip = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered c.adx c.base k (prepared c.adx k s)) := by
  have a := prepare_effect c.adx k s h.live
  have st := a.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.1
  obtain ⟨pc,sp,m,alive,regs⟩ := call_transfer c.adx c.base k (prepared c.adx k s)
  refine ⟨h,call_path h.active.ready p h.live h.regs.stack (h.target k),?_,pc,?_,?_,alive.trans a.2.2.2.2.2.2.1,
    (regs .rdi (by decide)).trans a.1,
    (regs .rsi (by decide)).trans a.2.1,
    (regs .rdx (by decide)).trans a.2.2.1,
    (regs .rbx (by decide)).trans a.2.2.2.2.2.2.2.1,
    (regs .rbp (by decide)).trans a.2.2.2.2.2.2.2.2.1,
    (regs .r12 (by decide)).trans a.2.2.2.2.2.2.2.2.2.1,
    (regs .r13 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.1,
    (regs .r14 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.1,
    (regs .r15 (by decide)).trans a.2.2.2.2.2.2.2.2.2.2.2.2⟩

  · have g := BatchInverse.Scratch.link h.active.ready.layout.good (by change 8 ≤ 72;decide)
    intro p hp
    unfold view
    change (prepared c.adx k s).regs.get .rsp = _ at st
    change (prepared c.adx k s).mem = _ at mem
    rw [m,st,mem,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ g.valid p (fun hit => hp (g.inside p hit)))
  · rw [sp]
    exact congrArg (· - 8#64) st
  · rw [m,sp,Crypto.X86_64.read64_write64]

theorem Launch.active (h : Launch c k s u) : Active c u := by
  have g := h.start.active.ready.layout.good.isolated
  exact h.start.active.step h.path (Preserved.stack h.store g.1 g.2.2.2)

theorem Launch.field (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (r : Parameters c s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,h.live,h.start.resume _,
    h.left.trans r.1,h.right.trans r.2.1,h.dest.trans r.2.2⟩

theorem Launch.inputs (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks op hi
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.Fft.X86_64
