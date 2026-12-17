import Proofs.KzgFk20.RISCVEntryTrace
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

structure ChildReturn (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  settings : t.reg 9#5 = s.reg 9#5
  coeff : t.reg 18#5 = s.reg 18#5
  work : t.reg 19#5 = s.reg 19#5
  result : t.reg 20#5 = s.reg 20#5
  proofs : t.reg 21#5 = s.reg 21#5
  points : t.reg 22#5 = s.reg 22#5
  index : t.reg 23#5 = s.reg 23#5

structure Pushed (w : Session) (b : Bool) (op : Site) (s u : CPU) : Prop where
  path : w.Parent b s (jumpTrace op s) u
  before : Held w.req w.frame s
  ready : w.Ready b u
  store : Outside w.frame.callee (view s) (view u)
  pc : u.pc = receiver w.base op
  stack : u.reg 2#5 = w.frame.low
  ret : u.reg 1#5 = link w.base op
  live : True
  a0 : u.reg 10#5 = s.reg 10#5
  a1 : u.reg 11#5 = s.reg 11#5
  a2 : u.reg 12#5 = s.reg 12#5
  a3 : u.reg 13#5 = s.reg 13#5
  a4 : u.reg 14#5 = s.reg 14#5
  settings : u.reg 9#5 = s.reg 9#5
  coeff : u.reg 18#5 = s.reg 18#5
  work : u.reg 19#5 = s.reg 19#5
  result : u.reg 20#5 = s.reg 20#5
  proofs : u.reg 21#5 = s.reg 21#5
  points : u.reg 22#5 = s.reg 22#5
  index : u.reg 23#5 = s.reg 23#5

theorem Ready.push (a : w.Ready b s) (h : Held w.req w.frame s)
    (p : s.pc = w.base + word (site op)) :
    w.Pushed b op s (entered op s) := by
  have path := a.jump_path h p

  obtain ⟨pc,ret,m,regs⟩ := call_transfer w.base op s p
  refine ⟨path,h,a.keep path,?_,pc,(regs 2#5 (by decide)).trans h.stack,ret,trivial,regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide)⟩
  intro q _;unfold view;rw [m]

theorem Pushed.preserved (a : w.Pushed b op s u) :
    Preserved w.req w.frame (view s) (view u) :=
  ⟨fun p hp _ => a.store p (mt (w.layout.child p) hp),
   fun p hp => a.store p (fun hit => w.layout.callee_saved p ⟨hit,hp⟩)⟩

theorem Pushed.recover (a : w.Pushed b op s u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.pc = link w.base op := by
  refine ⟨⟨?_,trivial,h.settings.trans (a.settings.trans a.before.settings),h.coeff.trans (a.coeff.trans a.before.coeff),h.work.trans (a.work.trans a.before.work),h.result.trans (a.result.trans a.before.result),h.proofs.trans (a.proofs.trans a.before.proofs)⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]

theorem Pushed.resume (a : w.Pushed b op s u) (r : Iteration w.req w.frame w.base (site op) e s)
    (h : ChildReturn u t) (ready : w.Ready b t) : w.At b t (site op + 4) e := by
  obtain ⟨ok,pc⟩ := a.recover h
  exact ⟨ready,⟨⟨ok,h.points.trans (a.points.trans r.points)⟩,pc,h.index.trans (a.index.trans r.index)⟩⟩

#print axioms Ready.push
#print axioms Pushed.resume

end Session

end Crypto.Kzg.Fk20.RISCV64
