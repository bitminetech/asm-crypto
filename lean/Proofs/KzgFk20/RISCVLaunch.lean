import Proofs.KzgFk20.RISCVPush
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
open Crypto.Kzg.G1Fft (pointSlot)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

structure Launch (w : Session) (b : Bool) (op : Site) (s u : CPU) (es : Events) (e : Nat) : Prop where
  path : w.Parent b s es u
  push : ∃ v, w.Pushed b op v u ∧ Iteration w.req w.frame w.base (site op) e v

theorem Launch.back (a : w.Launch b op s u es e) (ret : ChildReturn u t)
    (ready : w.Ready b t) : w.At b t (site op + 4) e := by
  obtain ⟨v,h,g⟩ := a.push
  exact h.resume g ret ready

theorem Launch.ready (a : w.Launch b op s u es e) : w.Ready b u := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.ready

theorem Launch.pc (a : w.Launch b op s u es e) : u.pc = receiver w.base op := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.pc

theorem Launch.stack (a : w.Launch b op s u es e) : u.reg 2#5 = w.frame.low := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.stack

theorem Launch.ret (a : w.Launch b op s u es e) : u.reg 1#5 = link w.base op := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.ret

theorem Launch.live (a : w.Launch b op s u es e) : True := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.live

def linearEntry (w : Session) (s : CPU) :=
  entered .linear (execute linearArgs s)
def linearEvents (w : Session) (s : CPU) :=
  observations linearArgs s ++ jumpTrace .linear (execute linearArgs s)

structure IntoLinear (w : Session) (b : Bool) (s u : CPU) (es : Events) (e : Nat) : Prop
    extends w.Launch b .linear s u es (e+1) where
  store : Outside w.frame.callee (Fk20.mark w.req e (view s)) (view u)
  arg0 : u.reg 10#5 = (w.req.combination e).points
  arg1 : u.reg 11#5 = (w.req.combination e).scalars
  arg2 : u.reg 12#5 = (w.req.combination e).count
  arg3 : u.reg 13#5 = (w.req.combination e).work
  arg4 : u.reg 14#5 = (w.req.combination e).result

theorem At.enter_linear (a : w.At b s 64 (e+1)) (he : e < 63) :
    w.IntoLinear b s (w.linearEntry s) (w.linearEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.linear_path he
  have p := (a.ready.keep path).push (op := .linear) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2,p.a3.trans ready.arg3,p.a4.trans ready.arg4⟩
  rw [← mem]
  exact p.store

theorem At.enter_linear_pair (a : w.At b s 64 (e+1)) (g : w.At b' t 64 (e+1)) (he : e < 63) :
    w.linearEvents s = w.linearEvents t ∧ (w.linearEvents s).length = 26 := by
  have front := a.linear_public g
  have x := (a.prepare_linear he).1.regs
  have y := (g.prepare_linear he).1.regs
  have back := jump_public .linear (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold linearEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def rootsEntry (w : Session) (s : CPU) :=
  entered .roots (execute rootsArgs s)
def rootsEvents (w : Session) (s : CPU) :=
  observations rootsArgs s ++ jumpTrace .roots (execute rootsArgs s)

structure IntoRoots (w : Session) (b : Bool) (s u : CPU) (es : Events) (e : Nat) : Prop
    extends w.Launch b .roots s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.reg 10#5 = w.order
  arg1 : u.reg 11#5 = w.req.roots.base

theorem At.enter_roots (a : w.At b s 266 e) :
    w.IntoRoots b s (w.rootsEntry s) (w.rootsEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.roots_path
  have p := (a.ready.keep path).push (op := .roots) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_roots_pair (a : w.At b s 266 e) (g : w.At b' t 266 e) :
    w.rootsEvents s = w.rootsEvents t ∧ (w.rootsEvents s).length = 7 := by
  have front := a.roots_public g
  have x := (a.prepare_roots).1.regs
  have y := (g.prepare_roots).1.regs
  have back := jump_public .roots (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold rootsEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def fftEntry (w : Session) (s : CPU) :=
  entered .fft (execute fftArgs s)
def fftEvents (w : Session) (s : CPU) :=
  observations fftArgs s ++ jumpTrace .fft (execute fftArgs s)

structure IntoFft (w : Session) (b : Bool) (s u : CPU) (es : Events) (e : Nat) : Prop
    extends w.Launch b .fft s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.reg 10#5 = w.req.points.base
  arg1 : u.reg 11#5 = w.count
  arg2 : u.reg 12#5 = w.req.roots.base

theorem At.enter_fft (a : w.At b s 292 e) :
    w.IntoFft b s (w.fftEntry s) (w.fftEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.fft_path
  have p := (a.ready.keep path).push (op := .fft) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_fft_pair (a : w.At b s 292 e) (g : w.At b' t 292 e) :
    w.fftEvents s = w.fftEvents t ∧ (w.fftEvents s).length = 7 := by
  have front := a.fft_public g
  have x := (a.prepare_fft).1.regs
  have y := (g.prepare_fft).1.regs
  have back := jump_public .fft (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold fftEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def reversalEntry (w : Session) (s : CPU) :=
  entered .reversal (execute reversalArgs s)
def reversalEvents (w : Session) (s : CPU) :=
  observations reversalArgs s ++ jumpTrace .reversal (execute reversalArgs s)

structure IntoReversal (w : Session) (b : Bool) (s u : CPU) (es : Events) (e : Nat) : Prop
    extends w.Launch b .reversal s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.reg 10#5 = w.req.points.base
  arg1 : u.reg 11#5 = w.count
  arg2 : u.reg 12#5 = w.stride

theorem At.enter_reversal (a : w.At b s 318 e) :
    w.IntoReversal b s (w.reversalEntry s) (w.reversalEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.reversal_path
  have p := (a.ready.keep path).push (op := .reversal) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_reversal_pair (a : w.At b s 318 e) (g : w.At b' t 318 e) :
    w.reversalEvents s = w.reversalEvents t ∧ (w.reversalEvents s).length = 6 := by
  have front := a.reversal_public g
  have x := (a.prepare_reversal).1.regs
  have y := (g.prepare_reversal).1.regs
  have back := jump_public .reversal (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold reversalEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def compressEntry (w : Session) (s : CPU) :=
  entered .compress (execute compressArgs s)
def compressEvents (w : Session) (s : CPU) :=
  observations compressArgs s ++ jumpTrace .compress (execute compressArgs s)

structure IntoCompress (w : Session) (b : Bool) (s u : CPU) (es : Events) (e : Nat) : Prop
    extends w.Launch b .compress s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.reg 10#5 = (pointSlot w.req.points e).base
  arg1 : u.reg 11#5 = (proofSlot w.req.out e).base

theorem At.enter_compress (a : w.At b s 342 e) :
    w.IntoCompress b s (w.compressEntry s) (w.compressEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.compress_path
  have p := (a.ready.keep path).push (op := .compress) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_compress_pair (a : w.At b s 342 e) (g : w.At b' t 342 e) :
    w.compressEvents s = w.compressEvents t ∧ (w.compressEvents s).length = 7 := by
  have front := a.compress_public g
  have x := (a.prepare_compress).1.regs
  have y := (g.prepare_compress).1.regs
  have back := jump_public .compress (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold compressEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

end Session

end Crypto.Kzg.Fk20.RISCV64
