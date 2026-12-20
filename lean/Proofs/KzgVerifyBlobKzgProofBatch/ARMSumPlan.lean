import Proofs.KzgVerifyBlobKzgProofBatch.ARMLastSum

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

structure Base (l : Caller.Layout) (v : Input) (caller s : State) : Prop where
  stack : s.sp = (frame caller).body
  cfg : s.readReg64 .x19 = l.settings
  scratch : s.readReg64 .x23 = l.work + 8#64
  out : s.readReg64 .x24 = l.valid

theorem Base.advance (d : Base l v caller s) (h : Movement ctx l v caller s t) :
    Base l v caller t :=
  ⟨h.stable.trans d.stack,h.fixed.cfg.trans d.cfg,h.fixed.scratch.trans d.scratch,h.fixed.out.trans d.out⟩

theorem Current.base (d : Current l v caller s) : Base l v caller s :=
  ⟨d.stack,d.cfg,d.scratch,d.out⟩

#print axioms Base.advance
#print axioms Current.base
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

structure AccessPlan (ctx : Context) (rom : Rom) (l : Caller.Layout) (v : Input)
    (a : Batch) (s : State) where
  weights : Weighting.AccessPlan ctx rom l v a s
  points : ∀ {h t}, Weighting.Run ctx rom v (l.scratch v) a s h t →
    DifferenceStage.AccessPlan ctx l v t
  sum : ∀ {h t k z}, Weighting.Run ctx rom v (l.scratch v) a s h t →
    DifferenceStage.Run ctx v (l.scratch v) 0 t k z →
    LinearStage.StartAccess ctx rom .differences l v z

noncomputable def AccessPlan.support (plan : AccessPlan ctx rom l v a s)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (pc : s.pc = ctx.base + 584#64) (live : s.status = .Running)
    (random : Transcript.Randomized v (l.scratch v) s.mem a) :
    Support ctx rom v (l.scratch v) a s := by
  refine ⟨plan.weights.support d valid space held pc live random,?_,?_⟩
  · intro h t run
    have pos := (Tail.start run d valid space held).1
    exact (plan.points run).support pos space held valid (run.result valid.ready).1
  · intro h t k z run points
    have pos := (Tail.start run d valid space held).1
    have rows := Differences.Progress.start (run.result valid.ready).1
    have movement := points.movement pos.toCurrent space held valid rows
    exact (plan.sum run points).lastSite (pos.toCurrent.advance movement space)
      (points.result valid.ready rows).2.1 points.live

theorem Run.frameState {tr : Trace} (run : Run ctx rom v (l.scratch v) a s tr z)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Tail.Base l v caller z ∧
    Caller.Progress ctx.parent l v (frame caller) 72 96 s.mem z.mem ∧ z.status = .Running := by
  cases run with
  | mk weights points sum =>
    obtain ⟨pos,first⟩ := Tail.start weights d valid space held
    have rows := Differences.Progress.start (weights.result valid.ready).1
    have step := points.movement pos.toCurrent space held valid rows
    have cur := pos.toCurrent.advance step space
    have last := sum.lastMovement cur valid space held
    exact ⟨cur.base.advance last,(first.trans step.progress).trans last.progress,sum.live⟩

#print axioms AccessPlan.support
#print axioms Run.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation
