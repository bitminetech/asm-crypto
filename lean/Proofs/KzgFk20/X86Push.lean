import Proofs.KzgFk20.X86EntryTrace
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

structure ChildReturn (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  settings : t.regs.get .rbx = s.regs.get .rbx
  coeff : t.regs.get .rbp = s.regs.get .rbp
  work : t.regs.get .r12 = s.regs.get .r12
  result : t.regs.get .r13 = s.regs.get .r13
  proofs : t.regs.get .r14 = s.regs.get .r14
  index : t.regs.get .r15 = s.regs.get .r15

structure Pushed (w : Session) (b : Bool) (op : Site) (s u : Cpu) : Prop where
  path : w.Parent b s (jumpTrace w.adx op s) u
  before : Held w.req w.frame s
  ready : w.Ready b u
  store : Outside w.frame.callee (view s) (view u)
  pc : u.rip = receiver w.adx w.base op
  stack : u.regs.get .rsp = w.frame.low - 8#64
  ret : u.mem.readSize .q (u.regs.get .rsp) = link w.base op
  live : u.ms = none
  a0 : u.regs.get .rdi = s.regs.get .rdi
  a1 : u.regs.get .rsi = s.regs.get .rsi
  a2 : u.regs.get .rdx = s.regs.get .rdx
  a3 : u.regs.get .rcx = s.regs.get .rcx
  a4 : u.regs.get .r8 = s.regs.get .r8
  settings : u.regs.get .rbx = s.regs.get .rbx
  coeff : u.regs.get .rbp = s.regs.get .rbp
  work : u.regs.get .r12 = s.regs.get .r12
  result : u.regs.get .r13 = s.regs.get .r13
  proofs : u.regs.get .r14 = s.regs.get .r14
  index : u.regs.get .r15 = s.regs.get .r15

theorem Ready.push (a : w.Ready b s) (h : Held w.req w.frame s)
    (p : s.rip = w.base + word (site op)) (target : canonical (receiver w.adx w.base op) = true) (room : 8 ≤ w.frame.child) :
    w.Pushed b op s (entered w.adx w.base op s) := by
  have path := a.jump_path h p target room

  obtain ⟨pc,sp,m,alive,regs⟩ := call_transfer w.adx w.base op s
  refine ⟨path,h,a.keep path,?_,pc,?_,?_,alive.trans h.live,regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide)⟩
  · have g := w.layout.good.link room
    intro q hp
    unfold view
    rw [m,h.stack,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ g.valid q (fun hit => hp (g.inside q hit)))
  · rw [sp]
    exact congrArg (· - 8#64) h.stack
  · rw [m,sp,Crypto.X86_64.read64_write64]

theorem Pushed.preserved (a : w.Pushed b op s u) :
    Preserved w.req w.frame (view s) (view u) :=
  ⟨fun p hp _ => a.store p (mt (w.layout.child p) hp),
   fun p hp => a.store p (fun hit => w.layout.callee_saved p ⟨hit,hp⟩)⟩

theorem Pushed.recover (a : w.Pushed b op s u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.rip = link w.base op := by
  refine ⟨⟨?_,h.live,h.settings.trans (a.settings.trans a.before.settings),h.coeff.trans (a.coeff.trans a.before.coeff),h.work.trans (a.work.trans a.before.work),h.result.trans (a.result.trans a.before.result),h.proofs.trans (a.proofs.trans a.before.proofs)⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]
  exact BitVec.sub_add_cancel _ _

theorem Pushed.resume (a : w.Pushed b op s u) (r : Iteration w.req w.frame w.base (site op) e s)
    (h : ChildReturn u t) (ready : w.Ready b t) : w.At b t (site op + 5) e := by
  obtain ⟨ok,pc⟩ := a.recover h
  exact ⟨ready,⟨⟨ok,trivial⟩,pc,h.index.trans (a.index.trans r.index)⟩⟩

#print axioms Ready.push
#print axioms Pushed.resume

end Session

end Crypto.Kzg.Fk20.X86_64
