import Proofs.KzgG1Lincomb.Push
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Advance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

theorem receiver_delta (adx : Bool) (base : Address) (k : Site) :
    receiver adx base k = base + BitVec.ofInt 64 (delta adx k) := by cases k <;> rfl

def entered (adx : Bool) (base : Address) (c : Site) (u : Cpu) := called base (site c) (delta adx c) u

theorem call_transfer (adx : Bool) (base : Address) (c : Site) (u : Cpu) :
    let t := entered adx base c u
    t.rip = receiver adx base c ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (link base c) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp [entered,called,link,receiver_delta,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (adx : Bool) (op : Site) :
    decodeAt adx (site op) = some (callAt (site op) (delta adx op)) := by
  cases op
  · exact (fragments adx).canonicalCallOK
  · exact (fragments adx).bucketCallOK
  · exact (fragments adx).runningCallOK
  · exact (fragments adx).partialCallOK
  · exact (fragments adx).totalCallOK
  · exact (fragments adx).twiceCallOK

structure Permission (w : Session) : Prop where
  room : 8 ≤ w.frame.child
  target : ∀ op, canonical (receiver w.adx w.base op) = true

def jumpTrace (w : Session) (op : Site) (s : Cpu) : Events := [(s.rip,callAt (site op) (delta w.adx op),[⟨true,s.regs.get .rsp-8#64,8⟩])]

theorem jump_public (h : w.Here b s (site op)) {b' : Bool} (k : w.Here b' t (site op)) :
    w.jumpTrace op s = w.jumpTrace op t := by
  rw [jumpTrace,jumpTrace,h.pc,k.pc,h.stack,k.stack]

theorem Here.jump_path (h : w.Here b s (site op)) (g : w.Permission) :
    w.Parent b s (w.jumpTrace op s) (entered w.adx w.base op s) := by
  have a := h.active.ready
  refine child_call_replay s (site op) (delta w.adx op) h.pc h.live (g.target op)
    a.code a.rights (jump_ok w.adx op) ?_ (by cases op <;> decide) ?_
  · cases w.adx <;> cases op <;> decide +kernel
  · rw [h.stack]
    rintro _ ⟨i,hi,rfl⟩
    have u := w.layout.good.link g.room
    exact a.write _ (.inr (w.layout.child _ (u.inside _ (caller_region_contains_offset _ u.valid i hi))))

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : Cpu) : Prop where
  incoming : w.Incoming b op c u
  store : Outside w.frame.callee (view s) (view u)
  stack : u.regs.get .rsp + 8#64 = s.regs.get .rsp
  result : u.regs.get .rbx = s.regs.get .rbx
  points : u.regs.get .rbp = s.regs.get .rbp
  count : u.regs.get .r12 = s.regs.get .r12
  buf : u.regs.get .r13 = s.regs.get .r13
  temp : u.regs.get .r14 = s.regs.get .r14
  cursor : u.regs.get .r15 = s.regs.get .r15

theorem Here.launch (h : w.Here b s (site op)) (g : w.Permission)
    (hc : c.Valid w.req.n op) (par : Params w.req w.frame c op s)
    (input : ChildInputs w.req w.frame c (view s) op) :
    Launch w b op c s (entered w.adx w.base op s) := by
  have path := h.jump_path g
  obtain ⟨pc,sp,m,alive,regs⟩ := call_transfer w.adx w.base op s
  have store : Outside w.frame.callee (view s) (view (entered w.adx w.base op s)) := by
    have k := w.layout.good.link g.room
    intro p hp
    unfold view
    rw [m,h.stack,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ k.valid p (fun hit => hp (k.inside p hit)))
  have ret : returnSite (entered w.adx w.base op s) = link w.base op := by
    rw [returnSite,m,sp,Crypto.X86_64.read64_write64]
  have active := h.active.step (h.active.ready.keep path)
    (.push w.layout store (local_perm (w := w) (b := b) path))
  exact ⟨⟨active,hc,pc,sp.trans (congrArg (· - 8#64) h.stack),ret,alive.trans h.live,
    ⟨(regs .rdi (by decide)).trans par.1,(regs .rsi (by decide)).trans par.2.1,
      fun ok => (regs .rdx (by decide)).trans (par.2.2 ok)⟩,
    (pass w.layout hc store).1 input⟩,store,by rw [sp,BitVec.sub_add_cancel],
    regs .rbx (by decide),
    regs .rbp (by decide),
    regs .r12 (by decide),
    regs .r13 (by decide),
    regs .r14 (by decide),
    regs .r15 (by decide)⟩

#print axioms Here.launch
end Session
end Crypto.Kzg.G1Lincomb.X86_64
