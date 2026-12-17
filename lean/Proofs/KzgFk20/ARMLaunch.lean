import Proofs.KzgFk20.ARMPush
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
open Crypto.Kzg.G1Fft (pointSlot)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

structure Launch (w : Session) (b : Bool) (op : Site) (s u : State) (es : Events) (e : Nat) : Prop where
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

theorem Launch.stack (a : w.Launch b op s u es e) : u.sp = w.frame.low := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.stack

theorem Launch.ret (a : w.Launch b op s u es e) : u.readReg64 .lr = link w.base op := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.ret

theorem Launch.live (a : w.Launch b op s u es e) : u.status = .Running := by
  obtain ⟨_,p,_⟩ := a.push
  exact p.live

def linearEntry (w : Session) (s : State) :=
  entered .linear (runDecoded linearArgs s)
def linearEvents (w : Session) (s : State) :=
  decodedEvents linearArgs s ++ jumpTrace .linear (runDecoded linearArgs s)

structure IntoLinear (w : Session) (b : Bool) (s u : State) (es : Events) (e : Nat) : Prop
    extends w.Launch b .linear s u es (e+1) where
  store : Outside w.frame.callee (Fk20.mark w.req e (view s)) (view u)
  arg0 : u.readReg64 .x0 = (w.req.combination e).points
  arg1 : u.readReg64 .x1 = (w.req.combination e).scalars
  arg2 : u.readReg64 .x2 = (w.req.combination e).count
  arg3 : u.readReg64 .x3 = (w.req.combination e).work
  arg4 : u.readReg64 .x4 = (w.req.combination e).result

theorem At.enter_linear (a : w.At b s 80 (e+1)) (he : e < 63) :
    w.IntoLinear b s (w.linearEntry s) (w.linearEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.linear_path he
  have p := (a.ready.keep path).push (op := .linear) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2,p.a3.trans ready.arg3,p.a4.trans ready.arg4⟩
  rw [← mem]
  exact p.store

theorem At.enter_linear_pair (a : w.At b s 80 (e+1)) (g : w.At b' t 80 (e+1)) (he : e < 63) :
    w.linearEvents s = w.linearEvents t ∧ (w.linearEvents s).length = 19 := by
  have front := a.linear_public g
  have x := (a.prepare_linear he).1.regs
  have y := (g.prepare_linear he).1.regs
  have back := jump_public .linear (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold linearEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def rootsEntry (w : Session) (s : State) :=
  entered .roots (runDecoded rootsArgs s)
def rootsEvents (w : Session) (s : State) :=
  decodedEvents rootsArgs s ++ jumpTrace .roots (runDecoded rootsArgs s)

structure IntoRoots (w : Session) (b : Bool) (s u : State) (es : Events) (e : Nat) : Prop
    extends w.Launch b .roots s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.readReg64 .x0 = w.order
  arg1 : u.readReg64 .x1 = w.req.roots.base

theorem At.enter_roots (a : w.At b s 280 e) :
    w.IntoRoots b s (w.rootsEntry s) (w.rootsEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.roots_path
  have p := (a.ready.keep path).push (op := .roots) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_roots_pair (a : w.At b s 280 e) (g : w.At b' t 280 e) :
    w.rootsEvents s = w.rootsEvents t ∧ (w.rootsEvents s).length = 5 := by
  have front := a.roots_public g
  have x := (a.prepare_roots).1.regs
  have y := (g.prepare_roots).1.regs
  have back := jump_public .roots (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold rootsEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def fftEntry (w : Session) (s : State) :=
  entered .fft (runDecoded fftArgs s)
def fftEvents (w : Session) (s : State) :=
  decodedEvents fftArgs s ++ jumpTrace .fft (runDecoded fftArgs s)

structure IntoFft (w : Session) (b : Bool) (s u : State) (es : Events) (e : Nat) : Prop
    extends w.Launch b .fft s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.readReg64 .x0 = w.req.points.base
  arg1 : u.readReg64 .x1 = w.count
  arg2 : u.readReg64 .x2 = w.req.roots.base

theorem At.enter_fft (a : w.At b s 300 e) :
    w.IntoFft b s (w.fftEntry s) (w.fftEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.fft_path
  have p := (a.ready.keep path).push (op := .fft) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_fft_pair (a : w.At b s 300 e) (g : w.At b' t 300 e) :
    w.fftEvents s = w.fftEvents t ∧ (w.fftEvents s).length = 5 := by
  have front := a.fft_public g
  have x := (a.prepare_fft).1.regs
  have y := (g.prepare_fft).1.regs
  have back := jump_public .fft (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold fftEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def reversalEntry (w : Session) (s : State) :=
  entered .reversal (runDecoded reversalArgs s)
def reversalEvents (w : Session) (s : State) :=
  decodedEvents reversalArgs s ++ jumpTrace .reversal (runDecoded reversalArgs s)

structure IntoReversal (w : Session) (b : Bool) (s u : State) (es : Events) (e : Nat) : Prop
    extends w.Launch b .reversal s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.readReg64 .x0 = w.req.points.base
  arg1 : u.readReg64 .x1 = w.count
  arg2 : u.readReg64 .x2 = w.stride

theorem At.enter_reversal (a : w.At b s 320 e) :
    w.IntoReversal b s (w.reversalEntry s) (w.reversalEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.reversal_path
  have p := (a.ready.keep path).push (op := .reversal) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1,p.a2.trans ready.arg2⟩
  rw [← mem]
  exact p.store

theorem At.enter_reversal_pair (a : w.At b s 320 e) (g : w.At b' t 320 e) :
    w.reversalEvents s = w.reversalEvents t ∧ (w.reversalEvents s).length = 4 := by
  have front := a.reversal_public g
  have x := (a.prepare_reversal).1.regs
  have y := (g.prepare_reversal).1.regs
  have back := jump_public .reversal (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold reversalEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

def compressEntry (w : Session) (s : State) :=
  entered .compress (runDecoded compressArgs s)
def compressEvents (w : Session) (s : State) :=
  decodedEvents compressArgs s ++ jumpTrace .compress (runDecoded compressArgs s)

structure IntoCompress (w : Session) (b : Bool) (s u : State) (es : Events) (e : Nat) : Prop
    extends w.Launch b .compress s u es e where
  store : Outside w.frame.callee (view s) (view u)
  arg0 : u.readReg64 .x0 = (pointSlot w.req.points e).base
  arg1 : u.readReg64 .x1 = (proofSlot w.req.out e).base

theorem At.enter_compress (a : w.At b s 340 e) :
    w.IntoCompress b s (w.compressEntry s) (w.compressEvents s) e := by
  obtain ⟨path,ready,mem⟩ := a.compress_path
  have p := (a.ready.keep path).push (op := .compress) ready.regs.toWorking.toHeld ready.regs.pc
  refine ⟨⟨path.append p.path,_,p,ready.regs⟩,?_,p.a0.trans ready.arg0,p.a1.trans ready.arg1⟩
  rw [← mem]
  exact p.store

theorem At.enter_compress_pair (a : w.At b s 340 e) (g : w.At b' t 340 e) :
    w.compressEvents s = w.compressEvents t ∧ (w.compressEvents s).length = 5 := by
  have front := a.compress_public g
  have x := (a.prepare_compress).1.regs
  have y := (g.prepare_compress).1.regs
  have back := jump_public .compress (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
  unfold compressEvents
  exact ⟨by rw [front.1,back],by rw [List.length_append,front.2];rfl⟩

end Session

end Crypto.Kzg.Fk20.ARM64
