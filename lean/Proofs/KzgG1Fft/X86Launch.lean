import Proofs.KzgG1Fft.X86CallPath
import Proofs.KzgG1Fft.Deliver

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b : Bool} {op : Site} {u : Cpu}

def returnSite (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : Cpu) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.k
  site : u.rip = receiver w.adx w.base op
  stack : u.regs.get .rsp = w.frame.low - 8#64
  linkReg : returnSite u = link w.base op
  live : u.ms = none
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = returnSite s
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  vals : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .rbp = s.regs.get .rbp
  roots : t.regs.get .r12 = s.regs.get .r12
  depth : t.regs.get .r14 = s.regs.get .r14
  stride : t.regs.get .r15 = s.regs.get .r15
  index : t.regs.get .r13 = s.regs.get .r13

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : Cpu) : Prop where
  start : w.At b s (.args op c)
  path : w.Parent b s (callEvents w.adx op s) u
  store : Crypto.Kzg.BatchInverse.Outside w.frame.callee (view s) (view u)
  incoming : Incoming w b op c u
  pre : Prepared op s (prepared w.adx op s)
  resume : ∀ t, Kept u t → Returned w.base op (prepared w.adx op s) t

theorem launch (h : w.At b s (.args op c)) (hc : c.Valid w.req.k) (v : Sample)
    (input : Inputs w.req w.frame c (view s) v op) (target : canonical (receiver w.adx w.base op) = true)
    (room : 8 ≤ w.frame.child) :
    Launch w b op c s (entered w.adx w.base op (prepared w.adx op s)) := by
  have pre : Prepared op s (prepared w.adx op s) := prepare_effect w.adx op s h.mark.regs.live
  have path := call_path h target room
  have par := params h.mark.regs (show Selected w.req w.frame s c op from h.mark.data) pre
  have st := pre.2.2.2.2.1.trans h.mark.regs.stack
  have mem := pre.2.2.2.2.2.1
  obtain ⟨pc,sp,m,alive,regs⟩ :=
    call_transfer w.adx w.base op (prepared w.adx op s)
  have store : Crypto.Kzg.BatchInverse.Outside w.frame.callee (view s) (view (entered w.adx w.base op (prepared w.adx op s))) := by
    have g := Crypto.Kzg.BatchInverse.Scratch.link w.layout.good room
    intro p hp
    unfold view
    rw [m,st,mem,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ g.valid p (fun hit => hp (g.inside p hit)))
  have ret : returnSite (entered w.adx w.base op (prepared w.adx op s)) = link w.base op := by
    rw [returnSite,m,sp,Crypto.X86_64.read64_write64]
  have active := h.active.step (h.active.ready.keep path)
    (.push w.layout store (local_perm (w := w) (b := b) path))
  refine ⟨h,path,store,⟨active,hc,pc,sp.trans (congrArg (· - 8#64) st),ret,
    alive.trans pre.2.2.2.2.2.2.1,
    ⟨(regs .rdi (by decide)).trans par.1,(regs .rsi (by decide)).trans par.2.1,
     fun ok => (regs .rdx (by decide)).trans (par.2.2 ok)⟩,
    (input.pass w.layout hc store).required⟩,pre,?_⟩
  intro t q
  exact ⟨q.live,q.pc.trans ret,by rw [q.stack,sp,BitVec.sub_add_cancel],
    q.vals.trans (regs .rbx (by decide)),
    q.count.trans (regs .rbp (by decide)),
    q.roots.trans (regs .r12 (by decide)),
    q.depth.trans (regs .r14 (by decide)),
    q.stride.trans (regs .r15 (by decide)),
    q.index.trans (regs .r13 (by decide))⟩

#print axioms launch
end Session

end Crypto.Kzg.G1Fft.X86_64
