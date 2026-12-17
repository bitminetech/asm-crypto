import Proofs.KzgG1Fft.ARMCallPath
import Proofs.KzgG1Fft.Deliver

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b : Bool} {op : Site} {u : State}

def returnSite (s : State) := s.readReg64 .lr

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : State) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.k
  site : u.pc = receiver w.base op
  stack : u.sp = w.frame.low
  linkReg : returnSite u = link w.base op
  live : u.status = .Running
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : State) : Prop where
  live : t.status = .Running
  pc : t.pc = returnSite s
  stack : t.sp = s.sp
  vals : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20
  roots : t.readReg64 .x21 = s.readReg64 .x21
  depth : t.readReg64 .x23 = s.readReg64 .x23
  stride : t.readReg64 .x24 = s.readReg64 .x24
  index : t.readReg64 .x25 = s.readReg64 .x25
  frame : t.readReg64 .x22 = s.readReg64 .x22
  low : t.readReg64 .x26 = s.readReg64 .x26
  high : t.readReg64 .x27 = s.readReg64 .x27

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : State) : Prop where
  start : w.At b s (.args op c)
  path : w.Parent b s (callEvents op s) u
  store : Crypto.Kzg.BatchInverse.Outside w.frame.callee (view s) (view u)
  incoming : Incoming w b op c u
  pre : Prepared op s (prepared op s)
  resume : ∀ t, Kept u t → Returned w.base op (prepared op s) t

theorem launch (h : w.At b s (.args op c)) (hc : c.Valid w.req.k) (v : Sample)
    (input : Inputs w.req w.frame c (view s) v op) :
    Launch w b op c s (entered op (prepared op s)) := by
  have pre : Prepared op s (prepared op s) := prepare_effect op s
  have path := call_path h
  have par := params h.mark.regs (show Selected w.req w.frame s c op from h.mark.data) pre w.space
  have st := pre.2.2.2.2.2.1.trans h.mark.regs.stack
  have mem := pre.2.2.2.2.2.2.1
  obtain ⟨pc,ret,sp,m,alive,regs⟩ :=
    call_transfer w.base op (prepared op s) (pre.positioned h.mark.pc)
  have store : Crypto.Kzg.BatchInverse.Outside w.frame.callee (view s) (view (entered op (prepared op s))) := by
    intro p _
    exact congrArg (fun a : Arm64.Memory => a.cells p) (m.trans mem)
  have active := h.active.step (h.active.ready.keep path)
    (.push w.layout store (local_perm (w := w) (b := b) path))
  refine ⟨h,path,store,⟨active,hc,pc,sp.trans st,ret,
    alive.trans (pre.2.2.2.1.trans h.mark.regs.live),
    ⟨(regs 0#5 (by decide)).trans par.1,(regs 1#5 (by decide)).trans par.2.1,
     fun ok => (regs 2#5 (by decide)).trans (par.2.2 ok)⟩,
    (input.pass w.layout hc store).required⟩,pre,?_⟩
  intro t q
  exact ⟨q.live,q.pc.trans ret,q.stack.trans sp,
    q.vals.trans (regs 19#5 (by decide)),
    q.count.trans (regs 20#5 (by decide)),
    q.roots.trans (regs 21#5 (by decide)),
    q.depth.trans (regs 23#5 (by decide)),
    q.stride.trans (regs 24#5 (by decide)),
    q.index.trans (regs 25#5 (by decide)),
    q.frame.trans (regs 22#5 (by decide)),
    q.low.trans (regs 26#5 (by decide)),
    q.high.trans (regs 27#5 (by decide))⟩

#print axioms launch
end Session

end Crypto.Kzg.G1Fft.ARM64
