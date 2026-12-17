import Proofs.KzgG1Fft.RISCVCallPath
import Proofs.KzgG1Fft.Deliver

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b : Bool} {op : Site} {u : CPU}

def returnSite (s : CPU) := s.reg 1#5

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : CPU) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.k
  site : u.pc = receiver w.base op
  stack : u.reg 2#5 = w.frame.low
  linkReg : returnSite u = link w.base op
  live : True
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : CPU) : Prop where
  live : True
  pc : t.pc = returnSite s
  stack : t.reg 2#5 = s.reg 2#5
  vals : t.reg 9#5 = s.reg 9#5
  count : t.reg 18#5 = s.reg 18#5
  roots : t.reg 19#5 = s.reg 19#5
  depth : t.reg 21#5 = s.reg 21#5
  stride : t.reg 22#5 = s.reg 22#5
  index : t.reg 23#5 = s.reg 23#5
  low : t.reg 24#5 = s.reg 24#5
  high : t.reg 25#5 = s.reg 25#5

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : CPU) : Prop where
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
  have par := params h.mark.regs (show Selected w.req w.frame s c op from h.mark.data) pre
  have st := pre.2.2.2.2.1.trans h.mark.regs.stack
  have mem := pre.2.2.2.2.2.1
  obtain ⟨pc,ret,m,regs⟩ :=
    call_transfer w.base op (prepared op s) (pre.positioned h.mark.pc)
  have store : Crypto.Kzg.BatchInverse.Outside w.frame.callee (view s) (view (entered op (prepared op s))) := by
    intro p _
    exact congrArg (fun a : Arm64.Memory => a.cells p) (m.trans mem)
  have active := h.active.step (h.active.ready.keep path)
    (.push w.layout store (local_perm (w := w) (b := b) path))
  refine ⟨h,path,store,⟨active,hc,pc,(regs 2#5 (by decide)).trans st,ret,
    trivial,
    ⟨(regs 10#5 (by decide)).trans par.1,(regs 11#5 (by decide)).trans par.2.1,
     fun ok => (regs 12#5 (by decide)).trans (par.2.2 ok)⟩,
    (input.pass w.layout hc store).required⟩,pre,?_⟩
  intro t q
  exact ⟨q.live,q.pc.trans ret,q.stack.trans (regs 2#5 (by decide)),
    q.vals.trans (regs 9#5 (by decide)),
    q.count.trans (regs 18#5 (by decide)),
    q.roots.trans (regs 19#5 (by decide)),
    q.depth.trans (regs 21#5 (by decide)),
    q.stride.trans (regs 22#5 (by decide)),
    q.index.trans (regs 23#5 (by decide)),
    q.low.trans (regs 24#5 (by decide)),
    q.high.trans (regs 25#5 (by decide))⟩

#print axioms launch
end Session

end Crypto.Kzg.G1Fft.RISCV64
