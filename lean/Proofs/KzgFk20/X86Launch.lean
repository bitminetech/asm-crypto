import Proofs.KzgFk20.X86Push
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
open Crypto.Kzg.G1Fft (pointSlot)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

structure Targets (w : Session) : Prop where
  target : ∀ k, canonical (receiver w.adx w.base k) = true
  room : 8 ≤ w.frame.child

structure Launch (w : Session) (b : Bool) (op : Site) (s u : Cpu) (es : Events) (e : Nat) : Prop where
  path : w.Parent b s es u
  push : ∃ v, w.Pushed b op v u ∧ Iteration w.req w.frame w.base (site op) e v

theorem Launch.back (a : w.Launch b op s u es e) (ret : ChildReturn u t)
    (ready : w.Ready b t) : w.At b t (site op + 5) e := by
  obtain ⟨v,h,g⟩ := a.push
  exact h.resume g ret ready

theorem Launch.ready (a : w.Launch b op s u es e) : w.Ready b u := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.ready

theorem Launch.pc (a : w.Launch b op s u es e) : u.rip = receiver w.adx w.base op := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.pc

theorem Launch.stack (a : w.Launch b op s u es e) : u.regs.get .rsp = w.frame.low - 8#64 := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.stack

theorem Launch.ret (a : w.Launch b op s u es e) : u.mem.readSize .q (u.regs.get .rsp) = link w.base op := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.ret

theorem Launch.live (a : w.Launch b op s u es e) : u.ms = none := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.live

def linearEntry (w : Session) (s : Cpu) :=
  entered w.adx w.base .linear (execute linearArgs s)
def linearEvents (w : Session) (s : Cpu) :=
  parentTrace linearArgs s ++ jumpTrace w.adx .linear (execute linearArgs s)

structure IntoLinear (w : Session) (b : Bool) (s u : Cpu) (es : Events) (e : Nat) : Prop
    extends w.Launch b .linear s u es (e+1) where
  store : Outside w.frame.callee (Fk20.mark w.req e (view s)) (view u)
  arg0 : u.regs.get .rdi = (w.req.combination e).points
  arg1 : u.regs.get .rsi = (w.req.combination e).scalars
  arg2 : u.regs.get .rdx = (w.req.combination e).count
  arg3 : u.regs.get .rcx = (w.req.combination e).work
  arg4 : u.regs.get .r8 = (w.req.combination e).result

theorem At.enter_linear (a : w.At b s 57 (e+1)) (he : e < 63) (ad : Targets w) :
    w.IntoLinear b s (w.linearEntry s) (w.linearEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.linear_path he
  have p := (a.ready.keep path).push (op := .linear) ready.regs.toWorking.toHeld ready.regs.pc (ad.target .linear) ad.room
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2,p.a3.trans ready.arg3,p.a4.trans ready.arg4⟩
  rw [← mem]
  exact p.store

theorem At.enter_linear_pair (a : w.At b s 57 (e+1)) (g : w.At b' t 57 (e+1)) (he : e < 63) :
    w.linearEvents s = w.linearEvents t ∧ (w.linearEvents s).length = 23 := by
  have front := a.linear_public g
  have x := (a.prepare_linear he).1.regs
  have y := (g.prepare_linear he).1.regs
  have back := jump_public w.adx .linear (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold linearEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def rootsEntry (w : Session) (s : Cpu) :=
  entered w.adx w.base .roots (execute (rootsArgs w.adx) s)
def rootsEvents (w : Session) (s : Cpu) :=
  parentTrace (rootsArgs w.adx) s ++ jumpTrace w.adx .roots (execute (rootsArgs w.adx) s)

structure IntoRoots (w : Session) (b : Bool) (s u : Cpu) (es : Events) (e : Nat) : Prop
    extends w.Launch b .roots s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.regs.get .rdi = w.order
  arg1 : u.regs.get .rsi = w.req.roots.base

theorem At.enter_roots (a : w.At b s 369 e) (ad : Targets w) :
    w.IntoRoots b s (w.rootsEntry s) (w.rootsEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.roots_path
  have p := (a.ready.keep path).push (op := .roots) ready.regs.toWorking.toHeld ready.regs.pc (ad.target .roots) ad.room
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_roots_pair (a : w.At b s 369 e) (g : w.At b' t 369 e) :
    w.rootsEvents s = w.rootsEvents t ∧ (w.rootsEvents s).length = 4 := by
  have front := a.roots_public g
  have x := (a.prepare_roots).1.regs
  have y := (g.prepare_roots).1.regs
  have back := jump_public w.adx .roots (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold rootsEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def fftEntry (w : Session) (s : Cpu) :=
  entered w.adx w.base .fft (execute (fftArgs w.adx) s)
def fftEvents (w : Session) (s : Cpu) :=
  parentTrace (fftArgs w.adx) s ++ jumpTrace w.adx .fft (execute (fftArgs w.adx) s)

structure IntoFft (w : Session) (b : Bool) (s u : Cpu) (es : Events) (e : Nat) : Prop
    extends w.Launch b .fft s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.regs.get .rdi = w.req.points.base
  arg1 : u.regs.get .rsi = w.count
  arg2 : u.regs.get .rdx = w.req.roots.base

theorem At.enter_fft (a : w.At b s 392 e) (ad : Targets w) :
    w.IntoFft b s (w.fftEntry s) (w.fftEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.fft_path
  have p := (a.ready.keep path).push (op := .fft) ready.regs.toWorking.toHeld ready.regs.pc (ad.target .fft) ad.room
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_fft_pair (a : w.At b s 392 e) (g : w.At b' t 392 e) :
    w.fftEvents s = w.fftEvents t ∧ (w.fftEvents s).length = 4 := by
  have front := a.fft_public g
  have x := (a.prepare_fft).1.regs
  have y := (g.prepare_fft).1.regs
  have back := jump_public w.adx .fft (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold fftEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def reversalEntry (w : Session) (s : Cpu) :=
  entered w.adx w.base .reversal (execute (reversalArgs w.adx) s)
def reversalEvents (w : Session) (s : Cpu) :=
  parentTrace (reversalArgs w.adx) s ++ jumpTrace w.adx .reversal (execute (reversalArgs w.adx) s)

structure IntoReversal (w : Session) (b : Bool) (s u : Cpu) (es : Events) (e : Nat) : Prop
    extends w.Launch b .reversal s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.regs.get .rdi = w.req.points.base
  arg1 : u.regs.get .rsi = w.count
  arg2 : u.regs.get .rdx = w.stride

theorem At.enter_reversal (a : w.At b s 420 e) (ad : Targets w) :
    w.IntoReversal b s (w.reversalEntry s) (w.reversalEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.reversal_path
  have p := (a.ready.keep path).push (op := .reversal) ready.regs.toWorking.toHeld ready.regs.pc (ad.target .reversal) ad.room
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_reversal_pair (a : w.At b s 420 e) (g : w.At b' t 420 e) :
    w.reversalEvents s = w.reversalEvents t ∧ (w.reversalEvents s).length = 4 := by
  have front := a.reversal_public g
  have x := (a.prepare_reversal).1.regs
  have y := (g.prepare_reversal).1.regs
  have back := jump_public w.adx .reversal (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold reversalEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def compressEntry (w : Session) (s : Cpu) :=
  entered w.adx w.base .compress (execute compressArgs s)
def compressEvents (w : Session) (s : Cpu) :=
  parentTrace compressArgs s ++ jumpTrace w.adx .compress (execute compressArgs s)

structure IntoCompress (w : Session) (b : Bool) (s u : Cpu) (es : Events) (e : Nat) : Prop
    extends w.Launch b .compress s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.regs.get .rdi = (pointSlot w.req.points e).base
  arg1 : u.regs.get .rsi = (proofSlot w.req.out e).base

theorem At.enter_compress (a : w.At b s 450 e) (ad : Targets w) :
    w.IntoCompress b s (w.compressEntry s) (w.compressEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.compress_path
  have p := (a.ready.keep path).push (op := .compress) ready.regs.toWorking.toHeld ready.regs.pc (ad.target .compress) ad.room
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_compress_pair (a : w.At b s 450 e) (g : w.At b' t 450 e) :
    w.compressEvents s = w.compressEvents t ∧ (w.compressEvents s).length = 5 := by
  have front := a.compress_public g
  have x := (a.prepare_compress).1.regs
  have y := (g.prepare_compress).1.regs
  have back := jump_public w.adx .compress (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold compressEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

end Session

end Crypto.Kzg.Fk20.X86_64
