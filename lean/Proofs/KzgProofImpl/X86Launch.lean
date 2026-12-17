import Proofs.KzgProofImpl.X86CallTrace

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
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

structure Running (c : Context) (s : Cpu) : Prop where
  active : Active c s
  regs : Registers c.entry s
  live : s.ms = none
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true

structure Launch (c : Context) (k : Site) (s u : Cpu) : Prop where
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
  settings : u.regs.get .rbx = s.regs.get .rbx
  poly : u.regs.get .rbp = s.regs.get .rbp
  z : u.regs.get .r12 = s.regs.get .r12
  work : u.regs.get .r13 = s.regs.get .r13
  proof : u.regs.get .r14 = s.regs.get .r14
  y : u.regs.get .r15 = s.regs.get .r15

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

theorem Running.launch (h : Running c s) (p : s.rip = c.base + BitVec.ofNat 64 (startPC k)) :
    Launch c k s (entered c.adx c.base k (prepared c.adx k s)) := by
  have a := prepare_effect c.adx k s h.live
  have st := a.2.2.2.2.1.trans h.regs.stack
  have mem := a.2.2.2.2.2.1
  obtain ⟨pc,sp,m,alive,regs⟩ := transfer c.adx c.base k (prepared c.adx k s)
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

  · have g := h.active.ready.layout.good.link (by change 8 ≤ 1488;decide)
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
  have l := h.start.active.ready.layout
  refine h.start.active.step h.path (Preserved.stack h.store l.child ?_)
  have g := l.good.fits
  exact l.good.separate 0 c.frame.child (c.frame.bytes-c.frame.saved) c.frame.saved
    (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)

theorem Launch.field (h : Launch c op.site s u) (hi : i < 4096)
    (r : Cursor c.entry s i op) : AtField c u i op :=
  ⟨h.active.ready,hi,h.pc,h.stack,h.ret,h.live,h.start.resume _,h.start.mulCode,
    h.left.trans r.operands.1,h.right.trans r.operands.2.1,h.dest.trans r.operands.2.2⟩

theorem Launch.inputs (h : Launch c op.site s u) (hi : i < 4096)
    (a : Inputs c.req c.frame i op (view s) x y) :
    Inputs c.req c.frame i op (view u) x y := by
  have l := h.active.ready.layout.blocks hi op
  refine ⟨Eq.trans ?_ a.left,Eq.trans ?_ a.right⟩
  · exact scalar_same l.x.valid l.x.width fun p hp => h.store p (fun e => l.x.above p ⟨hp,e⟩)
  · exact scalar_same l.y.valid l.y.width fun p hp => h.store p (fun e => l.y.above p ⟨hp,e⟩)

end Crypto.Kzg.ProofImpl.X86_64
