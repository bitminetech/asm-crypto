import Proofs.KzgFk20.ARMEntryTrace
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

structure ChildReturn (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  settings : t.readReg64 .x19 = s.readReg64 .x19
  coeff : t.readReg64 .x20 = s.readReg64 .x20
  work : t.readReg64 .x21 = s.readReg64 .x21
  result : t.readReg64 .x22 = s.readReg64 .x22
  proofs : t.readReg64 .x23 = s.readReg64 .x23
  points : t.readReg64 .x24 = s.readReg64 .x24
  index : t.readReg64 .x25 = s.readReg64 .x25

structure Pushed (w : Session) (b : Bool) (op : Site) (s u : State) : Prop where
  path : w.Parent b s (jumpTrace op s) u
  before : Held w.req w.frame s
  ready : w.Ready b u
  store : Outside w.frame.callee (view s) (view u)
  pc : u.pc = receiver w.base op
  stack : u.sp = w.frame.low
  ret : u.readReg64 .lr = link w.base op
  live : u.status = .Running
  a0 : u.readReg64 .x0 = s.readReg64 .x0
  a1 : u.readReg64 .x1 = s.readReg64 .x1
  a2 : u.readReg64 .x2 = s.readReg64 .x2
  a3 : u.readReg64 .x3 = s.readReg64 .x3
  a4 : u.readReg64 .x4 = s.readReg64 .x4
  settings : u.readReg64 .x19 = s.readReg64 .x19
  coeff : u.readReg64 .x20 = s.readReg64 .x20
  work : u.readReg64 .x21 = s.readReg64 .x21
  result : u.readReg64 .x22 = s.readReg64 .x22
  proofs : u.readReg64 .x23 = s.readReg64 .x23
  points : u.readReg64 .x24 = s.readReg64 .x24
  index : u.readReg64 .x25 = s.readReg64 .x25

theorem Ready.push (a : w.Ready b s) (h : Held w.req w.frame s)
    (p : s.pc = w.base + word (site op)) :
    w.Pushed b op s (entered op s) := by
  have path := a.jump_path h p

  obtain ⟨pc,ret,sp,m,alive,regs⟩ := call_transfer w.base op s p
  refine ⟨path,h,a.keep path,?_,pc,sp.trans h.stack,ret,alive.trans h.live,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro q _;unfold view;rw [m]
  all_goals simp (config := {decide := true}) [State.readReg64,RegFile.read,regs]

theorem Pushed.preserved (a : w.Pushed b op s u) :
    Preserved w.req w.frame (view s) (view u) :=
  ⟨fun p hp _ => a.store p (mt (w.layout.child p) hp),
   fun p hp => a.store p (fun hit => w.layout.callee_saved p ⟨hit,hp⟩)⟩

theorem Pushed.recover (a : w.Pushed b op s u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.pc = link w.base op := by
  refine ⟨⟨?_,h.live,h.settings.trans (a.settings.trans a.before.settings),h.coeff.trans (a.coeff.trans a.before.coeff),h.work.trans (a.work.trans a.before.work),h.result.trans (a.result.trans a.before.result),h.proofs.trans (a.proofs.trans a.before.proofs)⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]

theorem Pushed.resume (a : w.Pushed b op s u) (r : Iteration w.req w.frame w.base (site op) e s)
    (h : ChildReturn u t) (ready : w.Ready b t) : w.At b t (site op + 4) e := by
  obtain ⟨ok,pc⟩ := a.recover h
  exact ⟨ready,⟨⟨ok,h.points.trans (a.points.trans r.points)⟩,pc,h.index.trans (a.index.trans r.index)⟩⟩

#print axioms Ready.push
#print axioms Pushed.resume

end Session

end Crypto.Kzg.Fk20.ARM64
